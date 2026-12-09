module

public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
public import Lib.Shimura.AbelianScheme.TangentCoordinates
import Lib.General.Geometry.GeometricPoints
import Lib.General.Geometry.PointsOfProperSchemes
import Lib.General.Geometry.SerreTheorem
import Lib.HilbertGalois.Carayol.CarayolMoritaDeformation
import Lib.HilbertGalois.Carayol.CarayolThetaStructure
import Lib.Shimura.AbelianScheme.IsogenyFlatness
import Lib.Shimura.AbelianScheme.Pairings
import Lib.Speed
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.Algebra.Algebra.Hom
import TauCeti.RingTheory.TrivSqZeroExt

/-!
# Drinfeld division & rigidity (`z₀ = z`) for Carayol `𝒪_B`-theta families

Proves `carayol_eq_of_lift_star_sub` (the PEL-free Carayol analogue of
`New.Variety.TangentBound.eq_of_lift_star_sub`): over an algebraically closed field `k` of prime
characteristic, if a deformation `z` of a rigid `CarayolThetaObject` `x₀` over `k[ε]` satisfies the
Morita-logarithm infinitesimal annihilation law `((star β_d - b) * c) • y = 0` for
`c ∈ ker (x₀ ≫ τ)` (discharged directly by `carayol_morita_lie_log`), and an additive homomorphism
`f : A_{z₀} ⟶ A_z` reduces to `(star β_d - b)` over `x₀`, then `z` is constant (`z₀ = z`).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField DualNumber TrivSqZeroExt
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section DrinfeldRigidity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section Helpers

open AlgebraicGeometry CategoryTheory NumberField DualNumber TrivSqZeroExt

variable {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
  [NumberField.IsCMField (cmCompositum F d)]
  {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
  {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
  {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
  {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}

omit [NumberField.IsTotallyReal F] in
private lemma carayol_smoothOfRelativeDimension {T : Scheme} (x : CarayolThetaObject X T) :
    SmoothOfRelativeDimension (carayolAbelianDim F) x.groupScheme.hom := by
  simp only [CarayolThetaObject.groupScheme, Over.pullback_obj_left, Over.pullback_obj_hom]
  infer_instance

omit [NumberField.IsTotallyReal F] in
private lemma carayol_hasClassLaws {T : Scheme} (x : CarayolThetaObject X T) :
    CarayolClassLaws (F := F) (d := d) x.lineBundle.picClass :=
  ⟨fun U u v ↦ by simpa [CarayolThetaObject.lineBundle, x.isGroupBaseChange.atPoint_picClass_pull]
    using X.class_laws.1 (x.isGroupBaseChange.pointEquiv u) (x.isGroupBaseChange.pointEquiv v),
   fun U u v ↦ by simpa [New.Pic.pairing, CarayolThetaObject.lineBundle,
      x.isGroupBaseChange.atPoint_picClass_pull]
    using X.class_laws.2 (x.isGroupBaseChange.pointEquiv u) (x.isGroupBaseChange.pointEquiv v)⟩

omit [NumberField.IsTotallyReal F] in
private lemma carayol_isGroupBaseChange_pullbackMap {T₀ T : Scheme}
    {x₀ : CarayolThetaObject X T₀} {x : CarayolThetaObject X T} {f : T₀ ⟶ T} (hf : f ≫ x = x₀) :
    New.IsGroupBaseChange f (x.pullbackMap hf) := by
  have h_comp : (x.pullbackMap hf).left ≫ x.toFamily.left = x₀.toFamily.left :=
    x.isGroupBaseChange.isPullback.lift_fst _ _ _
  have h_square : IsPullback ((x.pullbackMap hf).left ≫ x.toFamily.left)
      x₀.groupScheme.hom X.total.hom x₀ := by
    simpa only [h_comp] using x₀.isGroupBaseChange.isPullback
  have hx₀_bc := x₀.isGroupBaseChange
  subst hf
  refine ⟨.of_right h_square (x.pullbackMap rfl).w x.isGroupBaseChange.isPullback, fun {U} ↦ ?_⟩
  let e := hx₀_bc.pointEquiv ≪≫ₗ (x.isGroupBaseChange.pointEquiv (T := (Over.map f).obj U)).symm
  have he u : (Over.map f).map u ≫ x.pullbackMap rfl = e u :=
    x.isGroupBaseChange.pointEquiv.eq_symm_apply.mpr (Over.OverMorphism.ext (u.left ≫= h_comp))
  exact ⟨fun u v ↦ by rw [he, he, he, e.map_add], fun c u ↦ by rw [he, he, e.map_smul]⟩

omit [NumberField.IsTotallyReal F] in
private lemma carayol_isIsogeny_smul_id {R : CommRingCat} [IsLocalRing R]
    (y : CarayolThetaObject X (Spec R)) {a : 𝓞 (cmCompositum F d)} (ha : a ≠ 0) :
    New.IsIsogeny (a • 𝟙 y.groupScheme) := by
  let N : ℕ := (Ideal.span {a}).absNorm
  obtain ⟨c, hc⟩ : ∃ c : 𝓞 (cmCompositum F d), c * a = N :=
    Ideal.mem_span_singleton'.mp (Ideal.span {a}).absNorm_mem
  have hN : N ≠ 0 := by simpa [N]
  have h_comp {b c : 𝓞 (cmCompositum F d)} (h : c * b = N) :
      (N • 𝟙 y.groupScheme).left = (b • 𝟙 y.groupScheme).left ≫ (c • 𝟙 y.groupScheme).left := by
    simp [← Over.comp_left, smul_smul, h, Nat.cast_smul_eq_nsmul]
  have h_fin : LocallyQuasiFinite ((a • 𝟙 y.groupScheme).left ≫ (c • 𝟙 y.groupScheme).left) := by
    rw [← h_comp hc]
    exact New.Variety.locallyQuasiFinite_of_pull_picClass
      (X.embeds.of_isPullback y.isGroupBaseChange.isPullback) (pow_ne_zero 2 hN)
      (New.Variety.pull_nsmul_eq_sq_smul (carayol_hasClassLaws y).1 N)
  have h_onto : Surjective ((c • 𝟙 y.groupScheme).left ≫ (a • 𝟙 y.groupScheme).left) := by
    rw [← h_comp ((mul_comm a c).trans hc)]
    exact New.IsAbelianScheme.nsmul_surjective N hN
  exact New.Variety.isIsogeny_of_locallyQuasiFinite _ (.of_comp _ (c • 𝟙 y.groupScheme).left)
    (.of_comp (c • 𝟙 y.groupScheme).left _)

private lemma carayol_isLinear_and_pairing_eq_of_reduction
    {k : Type} [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime]
    {x₀ : CarayolThetaObject X (Spec (CommRingCat.of k))}
    {x x' : CarayolThetaObject X (Spec (CommRingCat.of (TrivSqZeroExt k k)))}
    {hq : New.Variety.sqZeroReduction k k ≫ x = x₀}
    {hq' : New.Variety.sqZeroReduction k k ≫ x' = x₀}
    (f : x.groupScheme ⟶ x'.groupScheme) [New.IsAdditive f]
    {a : 𝓞 (cmCompositum F d)} (hf : x.pullbackMap hq ≫ f = a • x'.pullbackMap hq') :
    New.IsLinear (R := 𝓞 (cmCompositum F d)) f ∧
    (∀ {T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))} (y : T ⟶ x.groupScheme),
      y ≫ f = 0 →
      ∀ (B : CommRingCat) (b : Spec B ⟶ Spec (CommRingCat.of k))
        (t : (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b) ⟶ T),
        t ≫ (a • y) = 0) ∧
    ∀ {s : Spec (CommRingCat.of (TrivSqZeroExt k k)) ⟶ Spec (CommRingCat.of k)}, s ≫ x₀ = x →
      ⦃T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))⦄ → ∀ (y z : T ⟶ x.groupScheme),
      x'.lineBundle.picClass.pairing (y ≫ f) (z ≫ f) =
        x.lineBundle.picClass.pairing (y ≫ (a • 𝟙 x.groupScheme)) (z ≫ (a • 𝟙 x.groupScheme)) := by
  let bc := carayol_isGroupBaseChange_pullbackMap hq
  let bc' := carayol_isGroupBaseChange_pullbackMap hq'
  have h_lb {y₀ : CarayolThetaObject X (Spec (CommRingCat.of (TrivSqZeroExt k k)))}
      (hy₀ : New.Variety.sqZeroReduction k k ≫ y₀ = x₀) :
      x₀.lineBundle = y₀.lineBundle.pull (y₀.pullbackMap hy₀).left :=
    (congrArg X.lineBundle.pull (y₀.isGroupBaseChange.isPullback.lift_fst _ _ _).symm).trans
      (New.LineBundle.pull_comp _ _ _)
  have h_red {T : Over (Spec (CommRingCat.of k))}
      (v : (Over.map (New.Variety.sqZeroReduction k k)).obj T ⟶ x.groupScheme) :
      v ≫ f = bc'.pointEquiv (bc.pointEquiv.symm (a • v)) ∧
      x'.lineBundle.picClass.atPoint (v ≫ f) = x.lineBundle.picClass.atPoint (a • v) := by
    obtain ⟨w, rfl⟩ := bc.pointEquiv.surjective v
    have h_fst : bc.pointEquiv w ≫ f = bc'.pointEquiv (a • w) := by
      simp [New.IsGroupBaseChange.pointEquiv_apply, ← bc'.linear.map_smul, hf]
    rw [← map_smul, LinearEquiv.symm_apply_apply]
    exact ⟨h_fst, by rw [h_fst, ← bc'.atPoint_picClass_pull, ← bc.atPoint_picClass_pull,
      ← h_lb hq', ← h_lb hq]⟩
  have h_isog_char : New.IsIsogeny (ringChar k • 𝟙 x.groupScheme) :=
    mod_cast carayol_isIsogeny_smul_id x (a := (ringChar k : 𝓞 (cmCompositum F d)))
      (Nat.cast_ne_zero.mpr (Fact.out : (ringChar k).Prime).ne_zero)
  refine ⟨⟨fun c ↦ ?_⟩, fun y hy B b t ↦ ?_, fun hs ↦ ?_⟩
  · have h_char_kills : ringChar k • ((c • 𝟙 x.groupScheme) ≫ f - c • f) = 0 :=
      carayol_infinitesimal_ringChar_smul_eq_zero (carayol_smoothOfRelativeDimension x') _
        fun B b t ↦ by
          rw [AddGrpObj.comp_sub, ← Category.assoc, New.ModuleObj.comp_smul, Category.comp_id,
            New.ModuleObj.comp_smul, (h_red _).1, (h_red _).1]
          simp only [map_smul, smul_comm a c, sub_self]
    refine (Over.epi_of_epi_left (ringChar k • 𝟙 x.groupScheme)).left_cancellation _ _
      (eq_of_sub_eq_zero (by simpa [← smul_sub, New.nsmul_comp] using h_char_kills))
  · have h_eq : bc'.pointEquiv (bc.pointEquiv.symm (a • (t ≫ y))) = bc'.pointEquiv 0 := by
      simpa [← Category.assoc, (h_red _).1] using t ≫= hy
    have h_zero : a • (t ≫ y) = 0 := by simpa using congrArg bc.pointEquiv (bc'.pointEquiv.injective h_eq)
    rwa [New.ModuleObj.comp_smul]
  · refine New.Variety.pairing_eq_of_fpqc_cover (carayol_isGroupBaseChange_pullbackMap hs).isPullback
      (ringChar k • 𝟙 _) f f _ _ fun T y z ↦ ?_
    let X₀ : Over (Spec (CommRingCat.of k)) := Over.mk (T.hom ≫ (New.specOver k _).hom)
    let Fr : (Over.map (New.Variety.sqZeroReduction k k)).obj
        (Over.mk (X₀.hom ≫ New.specMap (New.Variety.frobPow
          (New.Variety.natCast_eq_zero_of_over_charP (𝟙 _)) 1))) ⟶ T :=
      Over.homMk (New.Variety.absFrobenius 1 X₀) <| by
        rw [New.Variety.absFrobenius_comm 1 X₀ (New.specOver ..),
          ← Category.id_comp (New.Variety.absFrobenius ..), New.Variety.comp_absFrobenius]
        simpa [X₀] using _ ≫= Spec.homEquiv.injective (by
          simp only [Spec.homEquiv_apply, Spec.preimage_map, Spec.preimage_comp, Category.assoc]
          ext : 2 <;> [ (ext : 2 <;> simp); (ext : 1 <;> simp [CharP.cast_eq_zero]) ])
    have h_frob {y₀ : CarayolThetaObject X (Spec (CommRingCat.of (TrivSqZeroExt k k)))}
        (u : T ⟶ y₀.groupScheme) :
        ringChar k • y₀.lineBundle.picClass.atPoint u = y₀.lineBundle.picClass.atPoint (Fr ≫ u) := by
      have h_pull := New.Variety.picClass_pull_absFrobenius 1 X₀
        ((X.embeds.of_isPullback y₀.isGroupBaseChange.isPullback).isLinearSystem.pull u.left)
      rwa [pow_one] at h_pull
    suffices h_mul : ringChar k • x'.lineBundle.picClass.pairing (y ≫ f) (z ≫ f) =
        ringChar k • x.lineBundle.picClass.pairing (a • y) (a • z) by
      simpa [(carayol_hasClassLaws _).1.pairing_nsmul_left, New.nsmul_comp, New.comp_nsmul]
        using h_mul
    simp [New.Pic.pairing, smul_sub, h_frob, ← New.add_comp, ← Category.assoc,
      (h_red _).right, New.comp_add]

private lemma carayol_exists_isAdditive_schemeMap_comp_eq_smul
    {k : Type} [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime]
    {x₀ : CarayolThetaObject X (Spec (CommRingCat.of k))}
    {x x' x₁ : CarayolThetaObject X (Spec (CommRingCat.of (TrivSqZeroExt k k)))}
    {hq : New.Variety.sqZeroReduction k k ≫ x = x₀}
    {hq' : New.Variety.sqZeroReduction k k ≫ x' = x₀}
    (f : x.groupScheme ⟶ x'.groupScheme) [New.IsAdditive f]
    {a : 𝓞 (cmCompositum F d)} (hf : x.pullbackMap hq ≫ f = a • x'.pullbackMap hq')
    (ha : a ≠ 0) (hq₁ : New.Variety.sqZeroReduction k k ≫ x₁ = x₀)
    (F' : x.groupScheme ⟶ x₁.groupScheme) [New.IsAdditive F']
    (c : 𝓞 (cmCompositum F d)) (hF : x.pullbackMap hq ≫ F' = (c * a) • x₁.pullbackMap hq₁)
    (h_ker :
      ∀ (S : Type) [CommRing S] [IsLocalRing S] [Algebra (TrivSqZeroExt k k) S]
          [Module.Finite (TrivSqZeroExt k k) S] [IsNoetherianRing S]
          (y : New.specOver (TrivSqZeroExt k k) S ⟶ x.groupScheme),
        y ≫ f = 0 → a • a • y = 0 → y ≫ F' = 0) :
    ∃ μ : x'.groupScheme ⟶ x₁.groupScheme,
      New.IsAdditive μ ∧ x'.pullbackMap hq' ≫ μ = c • x₁.pullbackMap hq₁ := by
  obtain ⟨h_lin, h_ker_agree, -⟩ := carayol_isLinear_and_pairing_eq_of_reduction f hf
  have h_artinian : IsArtinianRing (TrivSqZeroExt k k) := IsArtinianRing.of_finite k _
  have h_isog_a : New.IsIsogeny (a • 𝟙 x₀.groupScheme) := carayol_isIsogeny_smul_id x₀ ha
  have h_surj : Surjective (x.pullbackMap hq).left :=
    MorphismProperty.of_isPullback (carayol_isGroupBaseChange_pullbackMap hq).isPullback.flip
      New.isSqZeroExt_fstHom.surjective_specMap
  have h_surj' : Surjective (x'.pullbackMap hq').left :=
    MorphismProperty.of_isPullback (carayol_isGroupBaseChange_pullbackMap hq').isPullback.flip
      New.isSqZeroExt_fstHom.surjective_specMap
  have h_closed' : IsClosedImmersion (x'.pullbackMap hq').left :=
    MorphismProperty.of_isPullback (carayol_isGroupBaseChange_pullbackMap hq').isPullback.flip
      (IsClosedImmersion.spec_of_surjective _ New.isSqZeroExt_fstHom.coe_surjective)
  have h_sq : (a • 𝟙 x₀.groupScheme).left ≫ (x'.pullbackMap hq').left =
      (x.pullbackMap hq).left ≫ f.left := by
    simpa [← hf] using congrArg CommaMorphism.left
      ((carayol_isGroupBaseChange_pullbackMap hq').linear.map_smul a (𝟙 x₀.groupScheme))
  have h_quasi : LocallyQuasiFinite f.left := by
    refine .of_finite_preimage_singleton _ fun z ↦ ?_
    have h_fin := ((a • 𝟙 x₀.groupScheme).left ≫ (x'.pullbackMap hq').left).finite_preimage_singleton z
    rw [h_sq] at h_fin
    exact .of_preimage h_fin h_surj.surj
  have : Surjective ((x.pullbackMap hq).left ≫ f.left) := by rw [← h_sq]; infer_instance
  have h_isog : New.IsIsogeny f :=
    New.Variety.isIsogeny_of_locallyQuasiFinite f h_quasi (.of_comp (x.pullbackMap hq).left f.left)
  have h_kill {T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))} (y : T ⟶ x.groupScheme)
      (hy : y ≫ f = 0) : a • a • y = 0 := by
    obtain ⟨S, ι, -, -, hι_closed, hι, h_univ⟩ :=
      New.Variety.exists_finite_kernel_ring h_isog.toIsFinite
    obtain ⟨z, rfl⟩ := h_univ y hy
    obtain ⟨γ, hγ⟩ : ∃ γ : S →ₐ[TrivSqZeroExt k k] S, New.specOver.map γ ≫ ι = a • ι :=
      New.specOver.map_bijective.surjective.exists.mp
        (h_univ (a • ι) (by rw [h_lin.smul_comp, hι, smul_zero]))
    obtain ⟨o, ho⟩ : ∃ o : S →ₐ[TrivSqZeroExt k k] TrivSqZeroExt k k, New.specOver.map o ≫ ι = 0 :=
      New.specOver.map_bijective.surjective.exists.mp (h_univ 0 (by simp))
    let s := (New.specOver (TrivSqZeroExt k k) S).hom
    have h_eps : (Spec.preimage s).hom eps = algebraMap (TrivSqZeroExt k k) S eps := by simp [s]
    let ψ := CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(Spec.preimage s).hom eps}))
    let B := CommRingCat.of (S ⧸ Ideal.span {(Spec.preimage s).hom eps})
    let b : Spec B ⟶ Spec (CommRingCat.of k) :=
      Spec.map (CommRingCat.ofHom (algebraMap k _) ≫ Spec.preimage s ≫ ψ)
    have hψ : Spec.map ψ ≫ s = b ≫ New.Variety.sqZeroReduction k k :=
      Spec.homEquiv.injective (by
        simp only [Spec.homEquiv_apply, Spec.preimage_map, Spec.preimage_comp, b]
        ext : 2 <;> [ (ext x; simp); simp [ψ] ])
    let u : (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b) ⟶
        New.specOver (TrivSqZeroExt k k) S := Over.homMk (Spec.map ψ) hψ
    have hu : u ≫ New.specOver.map γ = u ≫ New.specOver.map (.comp (Algebra.ofId ..) o) :=
      (Over.mono_of_mono_left ι).right_cancellation _ _ <| by
        simpa [← New.specOver.map_comp_assoc, -map_smul, hγ, ho] using h_ker_agree ι hι B b u
    have h_split (s₀ : S) :
        ∃ d₀ : S, γ s₀ = (Spec.preimage s).hom eps * d₀ + Algebra.ofId _ S (o s₀) := by
      have h_eq : ψ.hom (γ s₀ - Algebra.ofId _ S (o s₀)) = 0 := by
        have h1 : ψ.hom (γ s₀) = ψ.hom (Algebra.ofId _ S (o s₀)) := by
          simpa [New.specOver.map, u] using congrArg (fun g ↦ (Spec.preimage g.left).hom s₀) hu
        rw [map_sub, h1, sub_self]
      exact Exists.imp (fun _ ↦ eq_add_of_sub_eq)
        (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h_eq))
    choose d₀ hd using h_split
    have hγγ : γ.comp γ = .comp (.comp (Algebra.ofId ..) o) γ := by
      ext s₀; simp [hd s₀, hd (d₀ s₀), h_eps, ← Algebra.smul_def, smul_smul]
    simpa [← New.specOver.map_comp_assoc, hγ, ho] using
      congrArg (fun φ ↦ z ≫ New.specOver.map φ ≫ ι) hγγ
  obtain ⟨μ, hμ_add, hμ⟩ := New.Variety.exists_isAdditive_comp_eq_of_isIsogeny f F'
    fun S _ _ _ _ _ y hy ↦ h_ker S y hy (h_kill y hy)
  have h_epi : Epi (a • 𝟙 x₀.groupScheme) := Over.epi_of_epi_left _
  refine ⟨μ, hμ_add, (cancel_epi ((Over.map (New.Variety.sqZeroReduction k k)).map
      (a • 𝟙 x₀.groupScheme))).mp ?_⟩
  have h1 := (carayol_isGroupBaseChange_pullbackMap hq').linear.map_smul a (𝟙 x₀.groupScheme)
  have h2 := (carayol_isGroupBaseChange_pullbackMap hq₁).linear.map_smul a (𝟙 x₀.groupScheme)
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at h1 h2
  rw [← Category.assoc, h1, ← hf, Category.assoc, hμ, hF, New.ModuleObj.comp_smul, h2, ← mul_smul]

end Helpers

/-- **Drinfeld division + rigidity (`z₀ = z`)**: over an algebraically closed field `k` of prime
characteristic, if `z` deforms a rigid `CarayolThetaObject` `x₀` over `k[ε]` with `z₀` constant,
every infinitesimal point `y` of `z.groupScheme` is killed by `(star β_d - b) * c` for
`c ∈ ker (x₀ ≫ τ)` (from `carayol_morita_lie_log`), and an additive homomorphism
`f : A_{z₀} ⟶ A_z` reduces to `(star β_d - b)` over `x₀`, then `z₀ = z`. -/
theorem carayol_eq_of_lift_star_sub {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H]
    {Lg : AddSubgroup H} {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
    {inclH : H →+ Lev} {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {k : Type} [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime]
    {x₀ : CarayolThetaObject X (Spec (CommRingCat.of k))} (hrig : CarayolHasSpanningCoords x₀)
    (hcard_unit : IsUnit (Nat.card H : k))
    {z : CarayolThetaObject X (Spec (CommRingCat.of (TrivSqZeroExt k k)))}
    (hq : New.Variety.sqZeroReduction k k ≫ z = x₀)
    (hρ : z ≫ τ = New.specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀ ≫ τ)
    {b : ℤ} {levInt : 𝓞 (cmCompositum F d)}
    (hlev_kill : ∀ l : Lev, levInt • l = 0)
    (hb : (Spec.preimage (x₀ ≫ τ)).hom (carayolHalfInt F d - b) = 0)
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hlev_cop : Ideal.span {levInt} ⊔
      RingHom.ker (Spec.preimage (x₀ ≫ τ)).hom *
        Ideal.span {(ringChar k : 𝓞 (cmCompositum F d)), star (carayolHalfInt F d) - b} = ⊤)
    (hinf_kill : ∀ (T : Over (Spec (CommRingCat.of (TrivSqZeroExt k k)))) (y : T ⟶ z.groupScheme),
      (∀ (B : CommRingCat) (b' : Spec B ⟶ Spec (CommRingCat.of k))
        (t : (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b') ⟶ T),
        t ≫ y = 0) →
      ∀ c ∈ RingHom.ker (Spec.preimage (x₀ ≫ τ)).hom,
        ((star (carayolHalfInt F d) - b) * c) • y = 0)
    (f : CarayolThetaObject.groupScheme (X := X) (New.specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀) ⟶
      z.groupScheme) [New.IsAdditive f]
    (hf : CarayolThetaObject.pullbackMap (X := X)
        (x := New.specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀)
        (x₀ := x₀) (f := New.Variety.sqZeroReduction k k)
        (by
          have hcomp : CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k)) ≫
              CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom = 𝟙 _ := by
            ext a; simp
          rw [← Category.assoc]
          change (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k)))) ≫ x₀ = x₀
          rw [← Spec.map_comp, hcomp, Spec.map_id, Category.id_comp]) ≫ f =
      (star (carayolHalfInt F d) - b) •
        CarayolThetaObject.pullbackMap (X := X) (x := z) (x₀ := x₀)
          (f := New.Variety.sqZeroReduction k k) hq) :
    New.specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀ = z := by
  let z₀ : CarayolThetaObject X (Spec (CommRingCat.of (TrivSqZeroExt k k))) :=
    New.specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀
  have hq₀ : New.Variety.sqZeroReduction k k ≫ z₀ = x₀ := by
    rw [← Category.assoc, ← Spec.map_comp, show CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k)) ≫
      CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom = 𝟙 _ by ext a; simp,
      Spec.map_id, Category.id_comp]
  obtain ⟨u, v, huv⟩ := hcop
  have h_ne : star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d)) ≠ 0 := fun h_zero ↦ by
    simpa [h_zero, hb] using congrArg (Spec.preimage (x₀ ≫ τ)).hom huv
  obtain ⟨-, f_red, f_pair⟩ := carayol_isLinear_and_pairing_eq_of_reduction (hq := hq₀) (hq' := hq) f hf
  obtain ⟨μ, hμ_add, hμ⟩ := carayol_exists_isAdditive_schemeMap_comp_eq_smul
    (x := z₀) (x' := z) (x₁ := z₀) f hf h_ne hq₀ ((star (carayolHalfInt F d) - b) • 𝟙 z₀.groupScheme)
    1 (by simp [z₀]) fun S _ _ _ _ _ y hy hyy ↦ by
      have h_zero : (carayolHalfInt F d - b) • (star (carayolHalfInt F d) - b) • y = 0 := by
        refine carayol_eq_zero_of_pairing_eq_zero hrig hcard_unit
          (b := New.specMap (algebraMap k (TrivSqZeroExt k k)))
          (t := (New.specOver (TrivSqZeroExt k k) S).hom) _ 1 (𝟙 _) ?_ fun T' u' w ↦ ?_
        · have h_char := carayol_infinitesimal_ringChar_smul_eq_zero
            (carayol_smoothOfRelativeDimension z₀)
            ((carayolHalfInt F d - b) • (star (carayolHalfInt F d) - b) • y)
            fun B b' t ↦ by rw [New.ModuleObj.comp_smul, f_red y hy B b' t, smul_zero]
          simpa [pow_one, z₀, New.comp_nsmul, New.ModuleObj.comp_smul] using
            (Over.homMk (𝟙 (Spec (CommRingCat.of S))) (Category.id_comp _) :
              Over.mk (𝟙 (Spec (CommRingCat.of S)) ≫ (New.specOver (TrivSqZeroExt k k) S).hom) ⟶
                New.specOver _ S) ≫= h_char
        · change z₀.lineBundle.picClass.pairing _ _ = 0
          have hadj := (carayol_hasClassLaws z₀).pairing_pow_smul_adjoint b 1
            ((star (carayolHalfInt F d) - b) • (u' ≫ y)) w
          have hfp := (f_pair rfl (u' ≫ y) w).symm
          simp only [pow_one, New.ModuleObj.comp_smul, Category.comp_id] at hadj hfp
          rw [New.ModuleObj.comp_smul, New.ModuleObj.comp_smul, hadj, hfp]
          simp [hy, New.Pic.pairing.eq_1 _ 0]
      rw [New.ModuleObj.comp_smul, Category.comp_id,
        ← one_smul (𝓞 (cmCompositum F d)) ((star (carayolHalfInt F d) - b) • y), ← huv,
        add_smul, ← smul_smul, h_zero, ← smul_smul, hyy, smul_zero, smul_zero, add_zero]
  obtain ⟨ν, hν_add, hν⟩ := carayol_exists_isAdditive_schemeMap_comp_eq_smul
    (x := z) (x' := z₀) (x₁ := z) μ hμ one_ne_zero hq (𝟙 z.groupScheme) 1 (by simp) (by simp)
  obtain ⟨ν_lin, -, ν_pair⟩ := carayol_isLinear_and_pairing_eq_of_reduction ν hν
  refine carayol_eq_of_hom_preserving_pairing_and_level hrig (by rw [Category.assoc, hρ]) ν
    (fun ⦃_⦄ u' v' ↦ by simpa using ν_pair rfl u' v') fun l ↦ ?_
  set d_lev := z₀.levelPoints l ≫ ν - z.levelPoints l
  have d_inf : ∀ (B : CommRingCat) (b' : Spec B ⟶ Spec (CommRingCat.of k))
      (t : (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b') ⟶ _), t ≫ d_lev = 0 := by
    intro B b' t
    let u₀ : Over.mk b' ⟶ x₀.groupScheme := Over.homMk
      (V := MonoidalCategory.tensorUnit (Over (Spec (CommRingCat.of k)))) b' (Category.comp_id _) ≫
      x₀.levelPoints l
    have h_pt (w : CarayolThetaObject X _) (hw : New.Variety.sqZeroReduction k k ≫ w = x₀) :
        t ≫ w.levelPoints l = (Over.map (New.Variety.sqZeroReduction k k)).map u₀ ≫ w.pullbackMap hw := by
      refine Over.OverMorphism.ext (w.isGroupBaseChange.isPullback.hom_ext ?_
        ((t ≫ w.levelPoints l).w.trans ((Over.map _).map u₀ ≫ w.pullbackMap hw).w.symm))
      have ht_w : t.left = b' ≫ New.Variety.sqZeroReduction k k := (Category.comp_id t.left).symm.trans t.w
      have h_fac : (w.pullbackMap hw).left ≫ w.toFamily.left = x₀.toFamily.left :=
        w.isGroupBaseChange.isPullback.lift_fst _ _ _
      rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, h_fac, Over.map_map_left]
      simp [u₀, CarayolThetaObject.levelPoints, w.isGroupBaseChange.pullSection_comp,
        x₀.isGroupBaseChange.pullSection_comp, ht_w, ← Category.assoc _ w, hw]
    rw [AddGrpObj.comp_sub, ← Category.assoc, h_pt z₀ hq₀, Category.assoc, hν, one_smul,
      ← h_pt z hq, sub_self]
  have h_lev : Ideal.span {levInt} ≤ Ideal.torsionOf (𝓞 (cmCompositum F d)) _ d_lev := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_torsionOf_iff]
    simp [d_lev, smul_sub, ← New.IsLinear.smul_comp, hlev_kill l, ← map_smul]
  have h_inf : RingHom.ker (Spec.preimage (x₀ ≫ τ)).hom *
        Ideal.span {(ringChar k : 𝓞 (cmCompositum F d)), star (carayolHalfInt F d) - b} ≤
      Ideal.torsionOf (𝓞 (cmCompositum F d)) _ d_lev := by
    rw [Ideal.span_insert, Ideal.mul_sup, sup_le_iff]
    refine ⟨Ideal.mul_le.mpr fun c _ r hr ↦ ?_, Ideal.mul_le.mpr fun c hc r hr ↦ ?_⟩
    · obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
      rw [Ideal.mem_torsionOf_iff, show c * ((ringChar k : 𝓞 _) * s) = (c * s) * (ringChar k : 𝓞 _)
        by ring, mul_smul, Nat.cast_smul_eq_nsmul,
        carayol_infinitesimal_ringChar_smul_eq_zero (carayol_smoothOfRelativeDimension z) d_lev d_inf,
        smul_zero]
    · obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
      rw [Ideal.mem_torsionOf_iff, show c * ((star (carayolHalfInt F d) - ↑b) * s) =
        s * ((star (carayolHalfInt F d) - ↑b) * c) by ring, mul_smul, hinf_kill _ d_lev d_inf c hc,
        smul_zero]
  exact eq_of_sub_eq_zero ((Ideal.torsionOf_eq_top_iff ..).mp (eq_top_mono (sup_le h_lev h_inf)
    hlev_cop))

end DrinfeldRigidity

end Lib.HilbertGalois.Carayol
