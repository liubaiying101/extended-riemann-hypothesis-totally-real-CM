module

public import Lib.HilbertModularForms.Geometry.Engine.RMHalfSpaceImmersion
public import Lib.HilbertModularForms.Geometry.Engine.RMLieAlgebraAction
import Lib.General.Geometry.SmoothnessCriterion
import Lib.HilbertModularForms.Geometry.Engine.RMTangentBound
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

/-!
# Smoothness of the Rapoport Locus and Unramified Abelian Locus (Discharge of `A2` at Odd `p`)

Combines the holomorphic immersion `RMHalfSpaceImmersion`, valuative-arc density of `X.ηU X.τ₀`,
the tangent bound `RMTangentBound`, and `New.Variety.exists_landsIn_smoothOfRelativeDimension` to
prove:
- `smoothOfRelativeDimension_rmRapoportOpen`: `rmRapoportOpen X` is smooth of relative dimension
  `[F : ℚ]` over `Spec O` at ALL odd primes `p ∤ |J|` (including odd ramified `p ∣ d_F`);
- `smoothOfRelativeDimension_rmOpenAbelianLocus`: all of `X.U_ab` is smooth of relative dimension
  `[F : ℚ]` over `Spec O` whenever `IsUnit (2 * |J| * d_F : O)`;
- unconditional instantiations over `Localization.Away (2 * |J|)` and `Localization.Away (2 * |J| * d_F)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  rcases eq_or_ne P ⊥ with rfl | hP0
  · refine eq_bot_iff.mpr fun n hn ↦ ?_
    by_contra hn0
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
    have hm : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible
        (Int.prime_iff_natAbs_prime.mpr (by simpa)).irreducible
    have hdvd : (p : ℤ) ∣ n := Ideal.mem_span_singleton.mp (Ideal.mem_sInf.mp hn ⟨bot_le, hm⟩)
    have hle : p ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn0) (Int.natCast_dvd.mp hdvd)
    omega
  · have : P.IsMaximal := hP.isMaximal hP0
    exact Ideal.jacobson_eq_self_of_isMaximal

private lemma ringChar_quot_ne_zero_of_away {a : ℤ} (m : Ideal (Localization.Away a))
    [m.IsMaximal] : ringChar (Localization.Away a ⧸ m) ≠ 0 := by
  have : IsJacobsonRing ℤ := isJacobsonRing_int
  have hmZ : (m.under ℤ).IsMaximal :=
    ((IsLocalization.isMaximal_iff_isMaximal_disjoint (Localization.Away a) a m).mp ‹_›).1
  have hmZ_ne : m.under ℤ ≠ ⊥ := by
    intro hbot
    have hm_bot : (⊥ : Ideal ℤ).IsMaximal := hbot ▸ hmZ
    let _ : Field (ℤ ⧸ (⊥ : Ideal ℤ)) := Ideal.Quotient.field ⊥
    have h2ne : (Ideal.Quotient.mk (⊥ : Ideal ℤ) 2) ≠ 0 := by
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]
      norm_num
    let x := (Ideal.Quotient.mk (⊥ : Ideal ℤ) 2)⁻¹
    have hx : (Ideal.Quotient.mk (⊥ : Ideal ℤ) 2) * x = 1 := mul_inv_cancel₀ h2ne
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective x
    rw [← hy, ← map_mul, ← map_one (Ideal.Quotient.mk (⊥ : Ideal ℤ))] at hx
    have h1 := Ideal.Quotient.eq.mp hx
    rw [Ideal.mem_bot] at h1
    omega
  obtain ⟨q, hq_mem, hq_ne⟩ := (m.under ℤ).ne_bot_iff.mp hmZ_ne
  have hq_nat : (q.natAbs : Localization.Away a ⧸ m) = 0 := by
    have hq_abs : (q.natAbs : ℤ) ∈ m.under ℤ := by
      rcases Int.natAbs_eq q with hq | hq <;>
        [exact hq ▸ hq_mem; exact neg_mem_iff.mp (hq ▸ hq_mem)]
    rw [← map_natCast (algebraMap ℤ (Localization.Away a ⧸ m)) q.natAbs,
      IsScalarTower.algebraMap_apply ℤ (Localization.Away a) (Localization.Away a ⧸ m),
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hq_abs
  intro h0
  have hdvd : ringChar (Localization.Away a ⧸ m) ∣ q.natAbs :=
    (ringChar.spec (Localization.Away a ⧸ m) q.natAbs).mp hq_nat
  rw [h0, zero_dvd_iff] at hdvd
  exact Int.natAbs_ne_zero.mpr hq_ne hdvd

private lemma isUnit_of_dvd_away {a d : ℤ} (hd : d ∣ a) : IsUnit (d : Localization.Away a) := by
  obtain ⟨k, rfl⟩ := hd
  have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (d * k)) (d * k)
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left (by simpa using h)

private lemma injective_awayLift_complex {a : ℤ} (ha : a ≠ 0) :
    Function.Injective (IsLocalization.Away.lift (S := Localization.Away a) a
      (IsUnit.mk0 (algebraMap ℤ ℂ a) (by simpa using ha))) := by
  let hu := IsUnit.mk0 (algebraMap ℤ ℂ a) (by simpa using ha)
  let f : Localization.Away a →+* ℂ := IsLocalization.Away.lift (S := Localization.Away a) a hu
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, m, hm⟩ := IsLocalization.Away.surj (S := Localization.Away a) a x
  have hfm : (m : ℂ) = 0 := by
    have := congrArg f hm
    rw [map_mul, hx, zero_mul, IsLocalization.Away.lift_eq (S := Localization.Away a) a hu m] at this
    simpa using this.symm
  have hm0 : m = 0 := Int.cast_eq_zero.mp hfm
  rw [hm0, map_zero] at hm
  exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).pow n).mul_left_eq_zero.mp
    (by simpa using hm)

theorem smoothOfRelativeDimension_rmRapoportOpen {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ}
    {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [IsNoetherianRing O]
    [IsJacobsonRing O] [Countable O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (h2 : IsUnit (2 : O)) (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (hmax : ∀ m : Ideal O, m.IsMaximal → ringChar (O ⧸ m) ≠ 0)
    {C : RMLevelClosure P he hn hr hr1 i ιO} (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    SmoothOfRelativeDimension (Module.finrank ℚ F)
      ((rmRapoportOpen X).ι ≫ X.U_ab.ι ≫ C.scheme.hom) := by
  let R_open := rmRapoportOpen X
  let s : X.U_ab.toScheme ⟶ Spec (.of O) := X.U_ab.ι ≫ C.scheme.hom
  have : LocallyOfFiniteType C.scheme.hom := by
    have := (rmLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO C).1
    infer_instance
  have : LocallyOfFiniteType s := inferInstance
  have : IsLocallyNoetherian X.U_ab.toScheme := LocallyOfFiniteType.isLocallyNoetherian s
  have h_pt (z : R_open.toScheme) : ∃ Vz : R_open.toScheme.Opens, z ∈ Vz ∧
      SmoothOfRelativeDimension (Module.finrank ℚ F) (Vz.ι ≫ R_open.ι ≫ s) := by
    let zU : X.U_ab.toScheme := R_open.ι z
    have hzR : zU ∈ R_open := z.2
    obtain ⟨_, ⟨W, hW_aff, rfl⟩, hzW, hWR⟩ :=
      X.U_ab.toScheme.isBasis_affineOpens.exists_subset_of_mem_open hzR R_open.isOpen
    have hW : IsAffineOpen W := hW_aff
    let B : CommRingCat := Γ(X.U_ab.toScheme, W)
    let pz : PrimeSpectrum B := hW.primeIdealOf ⟨zU, hzW⟩
    obtain ⟨𝔪, h𝔪_max, hp_le⟩ := Ideal.exists_le_maximal pz.asIdeal pz.isPrime.ne_top
    let 𝔪_pt : PrimeSpectrum B := ⟨𝔪, h𝔪_max.isPrime⟩
    let z_max : X.U_ab.toScheme := hW.fromSpec 𝔪_pt
    have hz_max_W : z_max ∈ W := by
      change z_max ∈ (W : Set _)
      rw [← hW.range_fromSpec]
      exact Set.mem_range_self 𝔪_pt
    have hz_spec : zU ⤳ z_max := by
      have hp_spec : pz ⤳ 𝔪_pt := (PrimeSpectrum.le_iff_specializes pz 𝔪_pt).mp hp_le
      simpa [z_max, pz, hW.fromSpec_primeIdealOf ⟨zU, hzW⟩] using
        hp_spec.map hW.fromSpec.continuous
    obtain ⟨ρ, hρ⟩ : ∃ ρ : CommRingCat.of O ⟶ B, Spec.map ρ = hW.fromSpec ≫ s :=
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
    have hp2 : p ≠ 2 := by
      intro hp2
      have h2_zero : (2 : O ⧸ mO) = 0 := by
        simpa [hp2] using (CharP.cast_eq_zero_iff (O ⧸ mO) p 2).mpr (by rw [hp2])
      exact (h2.map (Ideal.Quotient.mk mO)).ne_zero (by simpa [map_ofNat] using h2_zero)
    have : CharP (O ⧸ mO) p := ringChar.charP (O ⧸ mO)
    let ι_mO : O ⧸ mO →+* B ⧸ 𝔪 := Ideal.quotientMap 𝔪 ρ.hom le_rfl
    have : CharP (B ⧸ 𝔪) p := charP_of_injective_ringHom ι_mO.injective p
    obtain ⟨_, v, arc, h_arc_ext, h_arc_pt⟩ :=
      New.exists_valuative_arc_of_isDenseFamily (S := X.U_ab.toScheme)
        (fun _ : Unit ↦ X.ηU X.τ₀) X.τ₀_dense z_max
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
    have hrap : LandsIn (specMap ϑ ≫ arc) R_open :=
      (harc_W.comp (specMap ϑ)).mono hWR
    have h_w0 : rmHalfSpaceOfFin (rmFinOfHalfSpace X.τ₀) = X.τ₀ := by
      ext pl
      simp [rmHalfSpaceOfFin, rmFinOfHalfSpace,
        UpperHalfPlane.ofComplex_apply_of_im_pos (X.τ₀ pl).im_pos]
    obtain ⟨U', h_arc_U', h_U'_smooth⟩ :=
      New.Variety.exists_landsIn_smoothOfRelativeDimension (d := Module.finrank ℚ F)
        (w₀ := rmFinOfHalfSpace X.τ₀) (emb := CommRingCat.ofHom ιO)
        (φ := fun w ↦ X.ηU (rmHalfSpaceOfFin w)) (V := V) (arc := arc) (ϑ := ϑ) s
        (rmHalfSpace_isHolomorphicImmersionAt P he hn hr hr1 i ιO X X.τ₀)
        (by simpa [h_w0] using h_arc_ext)
        (fun w ↦ by rw [← Category.assoc, X.ηU_eq]; exact (C.point (rmHalfSpaceOfFin w)).w)
        hιO
        (rmHalfSpace_eventually_specializes P he hn hr hr1 i ιO X)
        (fun M τ hred hbase hconst ↦
          rm_finrank_tangent_le_of_rapoport hT X h_arc_ext hp2 ϑ hrap M τ hred hbase hconst)
    have hzU_mem : zU ∈ U' :=
      hz_spec.mem_open U'.isOpen (h_arc_pt ▸ landsIn_iff_mem.mp h_arc_U')
    refine ⟨R_open.ι ⁻¹ᵁ U', hzU_mem, ?_⟩
    have h_fac : (R_open.ι ⁻¹ᵁ U').ι ≫ R_open.ι ≫ s =
        (R_open.ι.resLE U' (R_open.ι ⁻¹ᵁ U') le_rfl) ≫ U'.ι ≫ s := by
      simp [Scheme.Hom.resLE_comp_ι_assoc]
    rw [h_fac]
    have := h_U'_smooth
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + Module.finrank ℚ F)
      ((R_open.ι.resLE U' (R_open.ι ⁻¹ᵁ U') le_rfl) ≫ U'.ι ≫ s))
  choose Vz hVz_mem hVz_smooth using h_pt
  have h_sup : (⨆ z : R_open.toScheme, Vz z) = ⊤ :=
    eq_top_iff.mpr fun z _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨z, hVz_mem z⟩
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} (Module.finrank ℚ F)) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (P := @SmoothOfRelativeDimension.{0} (Module.finrank ℚ F))
  exact (IsZariskiLocalAtSource.iff_of_iSup_eq_top
    (P := @SmoothOfRelativeDimension.{0} (Module.finrank ℚ F)) Vz h_sup).mpr hVz_smooth

theorem smoothOfRelativeDimension_rmOpenAbelianLocus {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ}
    {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [IsNoetherianRing O]
    [IsJacobsonRing O] [Countable O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (h2 : IsUnit (2 : O)) (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (hdiscr : IsUnit (NumberField.discr F : O))
    (hmax : ∀ m : Ideal O, m.IsMaximal → ringChar (O ⧸ m) ≠ 0)
    {C : RMLevelClosure P he hn hr hr1 i ιO} (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    SmoothOfRelativeDimension (Module.finrank ℚ F) (X.U_ab.ι ≫ C.scheme.hom) := by
  have htop : rmRapoportOpen X = ⊤ := rmRapoportOpen_eq_top_of_isUnit_discr hdiscr X
  have hrap := smoothOfRelativeDimension_rmRapoportOpen hιO h2 hT hmax X
  have : IsIso (rmRapoportOpen X).ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top (rmRapoportOpen X).ι (by simpa using htop)
  have h_eq : X.U_ab.ι ≫ C.scheme.hom =
      inv (rmRapoportOpen X).ι ≫ (rmRapoportOpen X).ι ≫ X.U_ab.ι ≫ C.scheme.hom := by
    simp
  rw [h_eq]
  have := hrap
  simpa using (inferInstance : SmoothOfRelativeDimension (0 + Module.finrank ℚ F)
    (inv (rmRapoportOpen X).ι ≫ (rmRapoportOpen X).ι ≫ X.U_ab.ι ≫ C.scheme.hom))

theorem nonempty_rmRapoportSmoothFamily_away (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr3 : 3 ≤ r) (hpad : RMHasPadding F r 1) (i : ℕ)
    (h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r))
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] :
    let O := Localization.Away (2 * (Nat.card (RMLevelIndex P e (r * r * n)) : ℤ))
    let ιO : O →+* ℂ := IsLocalization.Away.lift _
      (IsUnit.mk0 (algebraMap ℤ ℂ (2 * (Nat.card (RMLevelIndex P e (r * r * n)) : ℤ)))
        (by simp))
    ∃ (C : RMLevelClosure P he hn hr (by omega) i ιO)
      (C0 : RMNullClosure P he hn hr (by omega) i ιO)
      (X : RMConcreteFamily P he hn hr (by omega) i ιO C)
      (fam : RMUniversalFamily F X.U_ab.toScheme C0.scheme.left),
      fam.abelian.toOver = X.A_U ∧
      (∀ τ : HilbertHalfSpace F, X.ηU τ ≫ fam.thetaNullProj = (C0.point τ).left) ∧
      (∀ τ : HilbertHalfSpace F, LandsIn (X.ηU τ) (rmRapoportOpen X)) ∧
      SmoothOfRelativeDimension (Module.finrank ℚ F)
        ((rmRapoportOpen X).ι ≫ X.U_ab.ι ≫ C.scheme.hom) := by
  let a : ℤ := 2 * (Nat.card (RMLevelIndex P e (r * r * n)) : ℤ)
  have ha : a ≠ 0 := by simp [a]
  let O := Localization.Away a
  let ιO : O →+* ℂ := IsLocalization.Away.lift _ (IsUnit.mk0 (algebraMap ℤ ℂ a) (by simp [a]))
  have hM_le : Submonoid.powers a ≤ nonZeroDivisors ℤ := by
    rintro x ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k ha)
  have : IsDomain O := IsLocalization.isDomain_localization hM_le
  have : IsIntegrallyClosed O :=
    isIntegrallyClosed_of_isLocalization O (Submonoid.powers a) hM_le
  have : IsNoetherianRing O := IsLocalization.isNoetherianRing (Submonoid.powers a) O inferInstance
  have : IsJacobsonRing O :=
    have : IsJacobsonRing ℤ := isJacobsonRing_int
    isJacobsonRing_localization a
  have : Countable O :=
    (show Function.Surjective (fun p : ℤ × Submonoid.powers a ↦ Localization.mk p.1 p.2) from
      fun x ↦ Localization.induction_on x fun p ↦ ⟨p, rfl⟩).countable
  have hιO : Function.Injective ιO := injective_awayLift_complex ha
  have h2 : IsUnit (2 : O) := isUnit_of_dvd_away (dvd_mul_right 2 _)
  have hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O) := by
    simpa using isUnit_of_dvd_away (dvd_mul_left (Nat.card (RMLevelIndex P e (r * r * n)) : ℤ) 2)
  have hmax : ∀ m : Ideal O, m.IsMaximal → ringChar (O ⧸ m) ≠ 0 :=
    fun m _ ↦ ringChar_quot_ne_zero_of_away m
  obtain ⟨C⟩ : Nonempty (RMLevelClosure P he hn hr (by omega) i ιO) := inferInstance
  obtain ⟨C0⟩ : Nonempty (RMNullClosure P he hn hr (by omega) i ιO) := inferInstance
  obtain ⟨X, fam, h_ab, h_proj⟩ :=
    exists_rmConcreteFamily P he hn hr hr3 hpad i h_deg ιO hT C C0
  exact ⟨C, C0, X, fam, h_ab, h_proj, fun τ ↦ rmComplexPoint_landsIn_rmRapoportOpen X τ,
    smoothOfRelativeDimension_rmRapoportOpen hιO h2 hT hmax X⟩

theorem nonempty_rmSmoothUniversalFamily_away (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr3 : 3 ≤ r) (hpad : RMHasPadding F r 1) (i : ℕ)
    (h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r))
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] :
    let O := Localization.Away
      (2 * (Nat.card (RMLevelIndex P e (r * r * n)) : ℤ) * NumberField.discr F)
    let ιO : O →+* ℂ := IsLocalization.Away.lift _
      (IsUnit.mk0 (algebraMap ℤ ℂ
          (2 * (Nat.card (RMLevelIndex P e (r * r * n)) : ℤ) * NumberField.discr F))
        (by simp [NumberField.discr_ne_zero F]))
    ∃ (C : RMLevelClosure P he hn hr (by omega) i ιO)
      (C0 : RMNullClosure P he hn hr (by omega) i ιO)
      (X : RMConcreteFamily P he hn hr (by omega) i ιO C)
      (fam : RMUniversalFamily F X.U_ab.toScheme C0.scheme.left),
      fam.abelian.toOver = X.A_U ∧
      (∀ τ : HilbertHalfSpace F, X.ηU τ ≫ fam.thetaNullProj = (C0.point τ).left) ∧
      SmoothOfRelativeDimension (Module.finrank ℚ F) (X.U_ab.ι ≫ C.scheme.hom) := by
  let a : ℤ := 2 * (Nat.card (RMLevelIndex P e (r * r * n)) : ℤ) * NumberField.discr F
  have ha : a ≠ 0 := by simp [a, NumberField.discr_ne_zero F]
  let O := Localization.Away a
  let ιO : O →+* ℂ :=
    IsLocalization.Away.lift _ (IsUnit.mk0 (algebraMap ℤ ℂ a) (by simp [a, NumberField.discr_ne_zero F]))
  have hM_le : Submonoid.powers a ≤ nonZeroDivisors ℤ := by
    rintro x ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k ha)
  have : IsDomain O := IsLocalization.isDomain_localization hM_le
  have : IsIntegrallyClosed O :=
    isIntegrallyClosed_of_isLocalization O (Submonoid.powers a) hM_le
  have : IsNoetherianRing O := IsLocalization.isNoetherianRing (Submonoid.powers a) O inferInstance
  have : IsJacobsonRing O :=
    have : IsJacobsonRing ℤ := isJacobsonRing_int
    isJacobsonRing_localization a
  have : Countable O :=
    (show Function.Surjective (fun p : ℤ × Submonoid.powers a ↦ Localization.mk p.1 p.2) from
      fun x ↦ Localization.induction_on x fun p ↦ ⟨p, rfl⟩).countable
  have hιO : Function.Injective ιO := injective_awayLift_complex ha
  have h2 : IsUnit (2 : O) :=
    isUnit_of_dvd_away (dvd_mul_of_dvd_left (dvd_mul_right 2 _) (NumberField.discr F))
  have hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O) := by
    simpa using isUnit_of_dvd_away
      (dvd_mul_of_dvd_left (dvd_mul_left (Nat.card (RMLevelIndex P e (r * r * n)) : ℤ) 2)
        (NumberField.discr F))
  have hdiscr : IsUnit (NumberField.discr F : O) := by
    simpa using isUnit_of_dvd_away (dvd_mul_left (NumberField.discr F) _)
  have hmax : ∀ m : Ideal O, m.IsMaximal → ringChar (O ⧸ m) ≠ 0 :=
    fun m _ ↦ ringChar_quot_ne_zero_of_away m
  obtain ⟨C⟩ : Nonempty (RMLevelClosure P he hn hr (by omega) i ιO) := inferInstance
  obtain ⟨C0⟩ : Nonempty (RMNullClosure P he hn hr (by omega) i ιO) := inferInstance
  obtain ⟨X, fam, h_ab, h_proj⟩ :=
    exists_rmConcreteFamily P he hn hr hr3 hpad i h_deg ιO hT C C0
  exact ⟨C, C0, X, fam, h_ab, h_proj,
    smoothOfRelativeDimension_rmOpenAbelianLocus hιO h2 hT hdiscr hmax X⟩

end Lib.HilbertModularForms.Geometry.Engine
