module

public import Lib.HilbertModularForms.Geometry.Engine.RMHomogFrob
public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Def
import Lib.General.Geometry.SmoothnessCriterion
import Lib.HilbertModularForms.Geometry.Engine.RMComplexDense
import Lib.HilbertModularForms.Geometry.Engine.RMDeformInj
import Lib.HilbertModularForms.Geometry.Engine.RMForgetfulModuli
import Lib.HilbertModularForms.Geometry.Engine.RMReducedLFT
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.TotallySplit

/-!
# `p = 2`-Inclusive Rigidity, Tangent Bound, and Smoothness of `rmModuli2`

Adapts point rigidity, deformation maps, tangent bounds, and smoothness to
`rmModuli2 := U♯ / A_{U♯}[2]` without assuming `p ≠ 2`, carrying `RMPicSqZeroBound` (proved via
Mumford §13 / `AbelianH1FieldDim`) and proving `smoothOfRelativeDimension_rmModuli2` at all
primes `p ∤ |J| * d_F`, including `p = 2`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

/-- **Smoothness of `rmModuli2` at ALL primes `p ∤ |J| * d_F`, INCLUDING `p = 2` (NO `h2`!)**. -/
theorem smoothOfRelativeDimension_rmModuli2
    [IsDomain O] [IsIntegrallyClosed O] [IsNoetherianRing O]
    [IsJacobsonRing O] [Countable O]
    (hιO : Function.Injective ιO)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (hdiscr : IsUnit (NumberField.discr F : O))
    (hmax : ∀ m : Ideal O, m.IsMaximal → ringChar (O ⧸ m) ≠ 0)
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (hpic : RMPicSqZeroBound Xsh) :
    SmoothOfRelativeDimension (Module.finrank ℚ F)
      (rmModuli2_quotient_props Xsh).2.2.2.2.2.2.exists.choose := by
  classical
  let toBase : rmModuli2 Xsh ⟶ Spec (.of O) :=
    (rmModuli2_quotient_props Xsh).2.2.2.2.2.2.exists.choose
  have htoBase : rmModuli2π Xsh ≫ toBase = Xsh.U_sh.ι ≫ Csh.scheme.hom :=
    (rmModuli2_quotient_props Xsh).2.2.2.2.2.2.exists.choose_spec
  obtain ⟨h_red, h_lft⟩ := rmModuli2_isReduced_and_locallyOfFiniteType Xsh toBase htoBase
  have : LocallyOfFiniteType toBase := h_lft
  have : IsLocallyNoetherian (rmModuli2 Xsh) :=
    LocallyOfFiniteType.isLocallyNoetherian toBase
  have : IsFinite (rmModuli2π Xsh) := (rmModuli2_quotient_props Xsh).1
  obtain ⟨A₂, _, eA, act, _, h_relDim, h_act_eA, -⟩ := exists_rmModuli2_descended_family Xsh
  let φ₂ (w : Fin (Module.finrank ℚ F) → ℂ) : Spec (.of ℂ) ⟶ rmModuli2 Xsh :=
    Xsh.ηU (rmHalfSpaceOfFin w, 0) ≫ rmModuli2π Xsh
  let w₀ : Fin (Module.finrank ℚ F) → ℂ := rmFinOfHalfSpace Xsh.τ₀
  obtain ⟨h_imm, h_dense, h_spec⟩ := rmModuli2_complex_immersion_and_dense Xsh
  have h_w0 : rmHalfSpaceOfFin w₀ = Xsh.τ₀ := by
    ext pl
    simp [w₀, rmHalfSpaceOfFin, rmFinOfHalfSpace,
      UpperHalfPlane.ofComplex_apply_of_im_pos (Xsh.τ₀ pl).im_pos]
  have h_pt (z : rmModuli2 Xsh) : ∃ Vz : (rmModuli2 Xsh).Opens, z ∈ Vz ∧
      SmoothOfRelativeDimension (Module.finrank ℚ F) (Vz.ι ≫ toBase) := by
    obtain ⟨_, ⟨W, hW_aff, rfl⟩, hzW, -⟩ :=
      (rmModuli2 Xsh).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
    have hW : IsAffineOpen W := hW_aff
    let B : CommRingCat := Γ(rmModuli2 Xsh, W)
    let pz : PrimeSpectrum B := hW.primeIdealOf ⟨z, hzW⟩
    obtain ⟨𝔪, h𝔪_max, hp_le⟩ := Ideal.exists_le_maximal pz.asIdeal pz.isPrime.ne_top
    let 𝔪_pt : PrimeSpectrum B := ⟨𝔪, h𝔪_max.isPrime⟩
    let z_max : rmModuli2 Xsh := hW.fromSpec 𝔪_pt
    have hz_max_W : z_max ∈ W := by
      change z_max ∈ (W : Set _)
      rw [← hW.range_fromSpec]
      exact Set.mem_range_self 𝔪_pt
    have hz_spec : z ⤳ z_max := by
      have hp_spec : pz ⤳ 𝔪_pt := (PrimeSpectrum.le_iff_specializes pz 𝔪_pt).mp hp_le
      simpa [z_max, pz, hW.fromSpec_primeIdealOf ⟨z, hzW⟩] using
        hp_spec.map hW.fromSpec.continuous
    obtain ⟨ρ, hρ⟩ : ∃ ρ : CommRingCat.of O ⟶ B, Spec.map ρ = hW.fromSpec ≫ toBase :=
      Spec.map_surjective _
    have hρ_ft : ρ.hom.FiniteType := by
      rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hρ]
      infer_instance
    let _ : Algebra O B := ρ.hom.toAlgebra
    have : Algebra.FiniteType O B := hρ_ft
    let _ : Field (B ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    have : Algebra.FiniteType O (B ⧸ 𝔪) :=
      Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType O B)
        (inferInstance : Algebra.FiniteType B (B ⧸ 𝔪))
    have : Module.Finite O (B ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing O (B ⧸ 𝔪)
    have : Algebra.IsIntegral O (B ⧸ 𝔪) := inferInstance
    let mO : Ideal O := 𝔪.comap ρ.hom
    have hmO_max : mO.IsMaximal := by
      let g : O →+* B ⧸ 𝔪 := (Ideal.Quotient.mk 𝔪).comp ρ.hom
      have hmO_eq : mO = (⊥ : Ideal (B ⧸ 𝔪)).comap g := by
        ext a
        simp [mO, g, Ideal.Quotient.eq_zero_iff_mem]
      rw [hmO_eq]
      exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal g (Algebra.isIntegral_def.mp ‹_›) ⊥
    let _ : Field (O ⧸ mO) := Ideal.Quotient.field mO
    let p : ℕ := ringChar (O ⧸ mO)
    have hp_ne0 : p ≠ 0 := hmax mO hmO_max
    have hp_prime : Nat.Prime p :=
      (CharP.char_is_prime_or_zero (O ⧸ mO) p).resolve_right hp_ne0
    have : Fact p.Prime := ⟨hp_prime⟩
    have : CharP (O ⧸ mO) p := ringChar.charP (O ⧸ mO)
    let ι_mO : O ⧸ mO →+* B ⧸ 𝔪 := Ideal.quotientMap 𝔪 ρ.hom le_rfl
    have : CharP (B ⧸ 𝔪) p := charP_of_injective_ringHom ι_mO.injective p
    obtain ⟨_, v, arc, h_arc_ext, h_arc_pt⟩ :=
      New.exists_valuative_arc_of_isDenseFamily (S := rmModuli2 Xsh)
        (fun _ : Unit ↦ φ₂ w₀) h_dense z_max
    let V := v.valuationSubring
    have harc_W : LandsIn arc W := landsIn_iff_mem.mpr (h_arc_pt ▸ hz_max_W)
    obtain ⟨α, hα⟩ : ∃ α : B ⟶ CommRingCat.of V, Spec.map α ≫ hW.fromSpec = arc :=
      landsIn_opensRange.mp (by rwa [hW.opensRange_fromSpec])
    have h_comap_𝔪 : (IsLocalRing.maximalIdeal V).comap α.hom = 𝔪 := by
      have h_pt_eq : hW.fromSpec ((Spec.map α) (IsLocalRing.closedPoint V)) =
          hW.fromSpec 𝔪_pt := by
        change (Spec.map α ≫ hW.fromSpec) (IsLocalRing.closedPoint (CommRingCat.of V)) = _
        rw [hα, h_arc_pt]
      have h_spec_eq := hW.isOpenImmersion_fromSpec.base_open.injective h_pt_eq
      exact congrArg PrimeSpectrum.asIdeal h_spec_eq
    let k0 := V ⧸ IsLocalRing.maximalIdeal V
    let _ : Field k0 := Ideal.Quotient.field (IsLocalRing.maximalIdeal V)
    let k := AlgebraicClosure k0
    let ϑ : V →+* k := (algebraMap k0 k).comp (Ideal.Quotient.mk (IsLocalRing.maximalIdeal V))
    have : IsLocalHom ϑ := by
      refine ⟨fun x hx ↦ ?_⟩
      by_contra hnu
      have hx_mem : x ∈ IsLocalRing.maximalIdeal V := (IsLocalRing.mem_maximalIdeal x).mpr hnu
      have hϑ0 : ϑ x = 0 := by
        simp [ϑ, Ideal.Quotient.eq_zero_iff_mem.mpr hx_mem]
      rw [hϑ0] at hx
      exact not_isUnit_zero hx
    let ι_V : B ⧸ 𝔪 →+* k :=
      Ideal.Quotient.lift 𝔪 (ϑ.comp α.hom) fun a ha ↦ by
        have haV : α.hom a ∈ IsLocalRing.maximalIdeal V := by
          change a ∈ (IsLocalRing.maximalIdeal V).comap α.hom
          rw [h_comap_𝔪]
          exact ha
        simp [ϑ, Ideal.Quotient.eq_zero_iff_mem.mpr haV]
    have : CharP k p := charP_of_injective_ringHom ι_V.injective p
    have h_arc_ext' : ValuativeArc.genericPt (O := V) ≫ arc =
        Xsh.ηU (Xsh.τ₀, 0) ≫ rmModuli2π Xsh := by
      rw [ValuativeArc.genericPt_eq]
      exact (show specMap v.valuationSubring.subtype ≫ arc = _ from by
        simpa [φ₂, h_w0] using h_arc_ext)
    let sq : ValuativeCommSq (rmModuli2π Xsh) :=
      { R := V, K := ℂ, i₁ := Xsh.ηU (Xsh.τ₀, 0), i₂ := arc,
        commSq := ⟨by
          change Xsh.ηU (Xsh.τ₀, 0) ≫ rmModuli2π Xsh = specMap (algebraMap V ℂ) ≫ arc
          rw [← ValuativeArc.genericPt_eq, h_arc_ext']⟩ }
    obtain ⟨l⟩ : Nonempty sq.commSq.LiftStruct :=
      ((UniversallyClosed.eq_valuativeCriterion.le _ _ _ inferInstance).1 sq).exists_lift
    let arc_U : Spec (.of V) ⟶ Xsh.U_sh.toScheme := l.l
    have hy_U : ValuativeArc.genericPt (O := V) ≫ arc_U = Xsh.ηU (Xsh.τ₀, 0) := by
      rw [ValuativeArc.genericPt_eq]
      exact l.fac_left
    have harc_fac : arc_U ≫ rmModuli2π Xsh = arc := l.fac_right
    have h_base_comp (w : Fin (Module.finrank ℚ F) → ℂ) :
        φ₂ w ≫ toBase = Spec.map (CommRingCat.ofHom ιO) := by
      dsimp only [φ₂]
      rw [Category.assoc, htoBase, ← Category.assoc, Xsh.ηU_eq]
      exact (Csh.point (rmHalfSpaceOfFin w, 0)).w
    obtain ⟨U', h_arc_U', h_U'_smooth⟩ :=
      New.Variety.exists_landsIn_smoothOfRelativeDimension (d := Module.finrank ℚ F)
        (w₀ := w₀) (emb := CommRingCat.ofHom ιO)
        (φ := φ₂) (V := V) (arc := arc) (ϑ := ϑ) toBase
        h_imm h_arc_ext h_base_comp hιO (Filter.Eventually.of_forall h_spec)
        (fun M τ hred hbase hconst ↦ by
          have h_pt_eq : (specMap ϑ ≫ arc_U) ≫ rmModuli2π Xsh = specMap ϑ ≫ arc := by
            rw [Category.assoc, harc_fac]
          exact rmModuli2_finrank_tangent_le hT hdiscr Xsh hpic A₂ eA act h_act_eA h_relDim
            toBase htoBase h_red hy_U ϑ M τ
            (hred.trans h_pt_eq.symm)
            (hbase.trans (by rw [h_pt_eq]))
            (fun x hx ↦ hconst x (hx.trans (by rw [h_pt_eq]))))
    exact ⟨U', hz_spec.mem_open U'.isOpen (h_arc_pt ▸ landsIn_iff_mem.mp h_arc_U'), h_U'_smooth⟩
  choose Vz hVz_mem hVz_smooth using h_pt
  have h_sup : (⨆ z : rmModuli2 Xsh, Vz z) = ⊤ :=
    eq_top_iff.mpr fun z _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨z, hVz_mem z⟩
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} (Module.finrank ℚ F)) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (P := @SmoothOfRelativeDimension.{0} (Module.finrank ℚ F))
  exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top
    (P := @SmoothOfRelativeDimension.{0} (Module.finrank ℚ F)) Vz h_sup).mpr hVz_smooth

end Lib.HilbertModularForms.Geometry.Engine
