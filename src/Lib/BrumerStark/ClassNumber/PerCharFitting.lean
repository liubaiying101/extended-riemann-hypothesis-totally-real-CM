module

public import Lib.BrumerStark.ClassNumber.ArtinFormalism
public import Lib.BrumerStark.ClassNumber.CharBridge
public import Lib.BrumerStark.ClassNumber.SigmaEll
public import Lib.BrumerStark.Statement.OddTarget
import Lib.BrumerStark.ClassNumber.ChiComponent
import Lib.BrumerStark.ClassNumber.PadicDVR
import Lib.BrumerStark.Core.FittingBridge
import Lib.BrumerStark.Core.LValueUnique
import Lib.BrumerStark.Selmer.Finite
import Lib.ClassField.Places.ProfiniteGalois
import Lib.ClassField.Places.ValuationSubrings
import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Card
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Basic

/-!
# Per-Character Fitting Divisibility (DK Lemma 5.3, eq. (63), Faithful Case)

For a CM abelian extension `H / K` of degree prime to `ℓ` and a faithful odd character
`α : Gal(H/K) →* Oˣ`, applying `FittingInclusionProp` with `G' = ⊤` (so `Σ_ℓ = ∅` and
`Sel_{Sram}^T(H)_R ≃ Cl^T(H)^∨_R` by Dasgupta–Kakde (2023), eq. (62)) gives
`#O / (α(Θ_{Sram,T}^#)) ∣ #(Cl^T(H)^∨ ⊗ O_α)` (DK Lemma 5.3, eq. (63)).

* `exists_bridge_charEval_stickelberger`: `α(Θ_{Sram,T}^#) ∈ O` and `L_{∅,T}(H/K, α, 0) ∈ ℂ` are
  images of one element of `B.baseRing` (all `v ∈ Sram` are ramified for faithful `α`).
* `card_quotient_charEval_dvd_card_rayDual`: the divisibility above.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative Pointwise

namespace Lib.BrumerStark.ClassNumber

/-- For faithful `α`, `α(Θ_{Sram,T}^#)` and `L_{∅,T}(H/K, α, 0)` come from a common element of the
bridge ring `B.baseRing`.

Proof sketch: take `b := (B.liftChar α).charEval (mapRingHom (algebraMap ℤ B.baseRing) Θ)`; use
`CharBridge.toO_charEval`, `CharBridge.toC_charEval`, `charEval_intCast_eq_sum`, `hΘ`, and
`smoothedLValueT_baseAscent_ramified_eq_empty` (`B.toComplex α` is injective by
`CharBridge.ker_toComplex`). -/
theorem exists_bridge_charEval_stickelberger
    (K H : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra K H] [IsAbelianGalois K H]
    (Sram T : Finset (HeightOneSpectrum (𝓞 K))) (hSram : IsRamifiedPrimeSet K H Sram)
    {O : Type} [CommRing O] (B : CharBridge O (H ≃ₐ[K] H))
    (α : (H ≃ₐ[K] H) →* Oˣ) (hα_inj : Function.Injective α)
    (Θ : MonoidAlgebra ℤ (H ≃ₐ[K] H)) (hΘ : IsStickelbergerSharpT K H Sram T Θ) :
    ∃ b : B.baseRing, B.toO b = α.charEval (MonoidAlgebra.mapRingHom _ (algebraMap ℤ O) Θ) ∧
      B.toC b = smoothedLValueT K H ∅ T (B.toComplex α) := by
  let b : B.baseRing :=
    (B.liftChar α).charEval (MonoidAlgebra.mapRingHom (H ≃ₐ[K] H) (algebraMap ℤ B.baseRing) Θ)
  refine ⟨b, B.toO_charEval α Θ, ?_⟩
  let _ : Fintype (H ≃ₐ[K] H) := Fintype.ofFinite (H ≃ₐ[K] H)
  have hC_inj : Function.Injective (B.toComplex α) :=
    (MonoidHom.ker_eq_bot_iff _).mp
      ((B.ker_toComplex α).trans ((MonoidHom.ker_eq_bot_iff α).mpr hα_inj))
  rw [B.toC_charEval, show (algebraMap ℤ ℂ) = Int.castRingHom ℂ from rfl,
    charEval_intCast_eq_sum]
  convert (hΘ (B.toComplex α)).trans
    (smoothedLValueT_baseAscent_ramified_eq_empty K H Sram T hSram hC_inj)

/-- **DK eq. (63), faithful case**: assuming `FittingInclusionProp`, for a faithful odd
`α : Gal(H/K) →* Oˣ` with `[H : K]` prime to `ℓ`,
`#O / (α(Θ_{Sram,T}^#)) ∣ #(O[G]_α ⊗_{ℤ[G]} Cl^T(H)^∨)` (`G = Gal(H/K)`, `G' = ⊤`).

Proof sketch: apply `hfit` with `G' = ⊤` (index `1 = ℓ ^ 0`); `sigmaEll K H Sram ⊤ = ∅` since a
ramified `v` has nontrivial inertia, hence `decompSubgroup ≠ ⊥`; so
`selmerToRayDualT_chiComponent_bijective_of_sigmaEll_empty` identifies `R ⊗ Sel` with `R ⊗ Cl^∨`.
Transport to `Ψ.charGroupRing` (`chiComponentEquivCharGroupRing`, one character), use the quadratic
presentation (`isPrincipal_fittingIdeal`), `Fitt = (det) ⊆ (θ)` so `det = u θ`, `det ≠ 0` by
finiteness (`finite_chiComponent_tensor_of_finite`), and `#N = #O/(det)` (as in
`chiComponent_fittingIdeal_eq_of_sigmaEll_empty`, `Set.charGroupRing.card_module_of_fittingIdeal_eq_span`);
conclude with `#O/(uθ) = #O/(u) · #O/(θ)`. -/
theorem card_quotient_charEval_dvd_card_rayDual
    {C : BaseFieldClass} (hfit : FittingInclusionFor C) {ℓ : ℕ} [Fact ℓ.Prime]
    (K H : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra K H] [IsAbelianGalois K H]
    (hC : C.pred K) (D : DKSData ℓ K H) (Sram : Finset (HeightOneSpectrum (𝓞 K)))
    (hSram : IsRamifiedPrimeSet K H Sram)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    [HasEnoughRootsOfUnity O (Monoid.exponent (H ≃ₐ[K] H))]
    (hcop : Nat.Coprime (Nat.card (H ≃ₐ[K] H)) ℓ)
    (α : (H ≃ₐ[K] H) →* Oˣ) (hα_inj : Function.Injective α)
    (hα_odd : α (cmConjAut K H) = -1)
    (Θ : MonoidAlgebra ℤ (H ≃ₐ[K] H)) (hΘ : IsStickelbergerSharpT K H Sram D.T Θ) :
    Nat.card (O ⧸ Ideal.span {α.charEval (MonoidAlgebra.mapRingHom _ (algebraMap ℤ O) Θ)}) ∣
      Nat.card (chiComponent O (H ≃ₐ[K] H) ⊤ (α.comp (⊤ : Subgroup (H ≃ₐ[K] H)).subtype) ⊗[MonoidAlgebra ℤ (H ≃ₐ[K] H)]
        tauCetiRayDualModuleT K H D.T) := by
  classical
  let G := H ≃ₐ[K] H
  let _ : Fintype G := Fintype.ofFinite G
  let G' : Subgroup G := ⊤
  let χ : G' →* Oˣ := α.comp G'.subtype
  let R := chiComponent O G G' χ
  let Ψ := componentCharSet O G G' χ
  let _ : Fintype Ψ := Fintype.ofFinite Ψ
  let N := R ⊗[MonoidAlgebra ℤ G] SelmerModule K H Sram D.T
  have hG'_coprime : Nat.Coprime (Nat.card G') ℓ := by
    simpa [G', Subgroup.card_top] using hcop
  have hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k := ⟨0, by simp [G']⟩
  have hG'_unit : IsUnit (Nat.card G' : O) := isUnit_natCast_of_coprime_padicInt hG'_coprime
  have _ : CharZero O := charZero_of_isDVR_padicInt ℓ O
  have hG_ne0 : (Nat.card G : O) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have _ : Finite (O ⧸ Ideal.span {(Nat.card G : O)}) :=
    finite_quotient_span_natCast_of_isDVR_padicInt ℓ O Nat.card_pos.ne'
  have hχ_faithful : Function.Injective χ := fun a b hab ↦ Subtype.ext (hα_inj hab)
  have hχ_odd : ∀ g : G', (g : G) = cmConjAut K H → χ g = -1 := fun g hg ↦ by
    change α g.1 = -1
    rw [hg, hα_odd]
  have hSig_empty : sigmaEll K H Sram G' = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hvS : v ∈ Sram := (Finset.mem_filter.mp hv).1
    obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 H)))
    let w : HeightOneSpectrum (𝓞 H) := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
    have hlo : w.asIdeal.LiesOver v.asIdeal := hQlo
    have hle : w.asIdeal.inertia G ≤ decompSubgroup K H w := fun σ hσ ↦ by
      apply HeightOneSpectrum.ext
      rw [asIdeal_actPlace]
      have hmap : Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom w.asIdeal =
          σ • w.asIdeal := by
        ext x
        rw [Ideal.mem_map_iff_of_surjective
          (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom
          (RingOfIntegers.mapRingEquiv σ.toRingEquiv).surjective]
        exact ⟨fun ⟨y, hy, he⟩ ↦ he ▸ Ideal.smul_mem_pointwise_smul σ y w.asIdeal hy,
          fun hx ↦ ⟨σ⁻¹ • x, inv_smul_smul σ w.asIdeal ▸
            Ideal.smul_mem_pointwise_smul σ⁻¹ x _ hx,
            by rw [show (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom (σ⁻¹ • x) =
              σ • (σ⁻¹ • x) from Subtype.ext rfl, smul_inv_smul]⟩⟩
      rw [hmap, MulAction.mem_stabilizer_iff.mp (Ideal.inertia_le_stabilizer w.asIdeal hσ)]
    have hinf : decompSubgroup K H w ⊓ G' = ⊥ := (Finset.mem_filter.mp hv).2 w hlo
    rw [show G' = ⊤ from rfl, inf_top_eq] at hinf
    have hbot : w.asIdeal.inertia G = ⊥ := eq_bot_iff.mpr (hle.trans hinf.le)
    have : v.asIdeal.IsMaximal := v.isMaximal
    have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    have : Algebra.HasSeparableResidueFieldsAt (𝓞 K) (𝓞 H) v.asIdeal := inferInstance
    have hcard : Nat.card (w.asIdeal.inertia G) = v.asIdeal.ramificationIdxIn (𝓞 H) :=
      Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal w.asIdeal
    rw [hbot, Subgroup.card_bot] at hcard
    exact (hSram v).mp hvS fun Q' hQ'p hQ'l ↦
      Ideal.ramificationIdx_eq_one_iff.mp
        (by rw [← Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q' G, ← hcard])
  obtain ⟨hqp_R, hle_mem⟩ :=
    hfit ℓ K H hC D Sram hSram O G' hG'_coprime hG'_index χ hχ_faithful hχ_odd Θ hΘ
  have hle_R : TauCeti.fittingIdeal R N 0 ≤ Ideal.span {algebraMap (MonoidAlgebra ℤ G) R Θ} :=
    fun x hx ↦ hle_mem x (memFittingIdealZero_of_mem_fittingIdeal hx)
  let eR : R ≃ₐ[O] Ψ.charGroupRing := chiComponentEquivCharGroupRing G' hG'_unit χ
  let _ : Algebra R Ψ.charGroupRing := eR.toRingHom.toAlgebra
  let N' := Ψ.charGroupRing ⊗[R] N
  let eLin : R ≃ₗ[R] Ψ.charGroupRing :=
    { toFun := eR, invFun := eR.symm, left_inv := eR.left_inv, right_inv := eR.right_inv,
      map_add' := eR.map_add, map_smul' := fun r a ↦ map_mul eR r a }
  let eN : N ≃ₗ[R] N' :=
    (TensorProduct.lid R N).symm.trans (TensorProduct.congr eLin (LinearEquiv.refl R N))
  have hP' : QuadraticallyPresented Ψ.charGroupRing N' := hqp_R.baseChange Ψ.charGroupRing
  let θ : Ψ.charGroupRing := eR (algebraMap (MonoidAlgebra ℤ G) R Θ)
  have hfitt_eq_map : TauCeti.fittingIdeal Ψ.charGroupRing N' 0 =
      Ideal.map (algebraMap R Ψ.charGroupRing) (TauCeti.fittingIdeal R N 0) :=
    TauCeti.fittingIdeal_baseChange (R := R) (S := Ψ.charGroupRing) N 0
  have hle_N' : TauCeti.fittingIdeal Ψ.charGroupRing N' 0 ≤ Ideal.span {θ} := by
    rw [hfitt_eq_map,
      show Ideal.span {θ} = Ideal.map (algebraMap R Ψ.charGroupRing)
        (Ideal.span {algebraMap (MonoidAlgebra ℤ G) R Θ}) from by
        rw [Ideal.map_span, Set.image_singleton]; rfl]
    exact Ideal.map_mono hle_R
  have hbij := selmerToRayDualT_chiComponent_bijective_of_sigmaEll_empty K H D Sram hSram O G'
    hG'_coprime hG'_index χ hχ_faithful hχ_odd hSig_empty
  have _ : Finite (R ⊗[MonoidAlgebra ℤ G] tauCetiRayDualModuleT K H D.T) :=
    finite_chiComponent_tensor_of_finite (ℓ := ℓ) O G' χ
  have hfin_N' : Finite N' :=
    Finite.of_equiv _ ((Equiv.ofBijective _ hbij).symm.trans eN.toEquiv)
  have hcard_N'_pos : 0 < Nat.card N' := Nat.card_pos
  obtain ⟨det, hfitt_det⟩ := hP'.isPrincipal_fittingIdeal.principal
  have hdet_nzd : det ∈ nonZeroDivisors Ψ.charGroupRing := by
    rw [Set.charGroupRing.mem_nonZeroDivisors_iff Ψ hG_ne0]
    intro ψ hψ0
    let K_frac := FractionRing O
    let evK : Ψ.charGroupRing →+* K_frac :=
      (algebraMap O K_frac).comp (Set.charGroupRing.evalAlgHom ψ.2).toRingHom
    let _ : Algebra Ψ.charGroupRing K_frac := evK.toAlgebra
    have hmap_bot : (TauCeti.fittingIdeal Ψ.charGroupRing N' 0).map evK = ⊥ := by
      rw [hfitt_det, Ideal.map_span, Set.image_singleton,
        show evK det = 0 from by simp [evK, Set.charGroupRing.evalAlgHom_apply, hψ0],
        Ideal.span_singleton_eq_bot]
    have hns : ¬ Subsingleton (K_frac ⊗[Ψ.charGroupRing] N') := by
      rw [← TauCeti.fittingIdeal_zero_map_eq_top_iff]
      change (TauCeti.fittingIdeal Ψ.charGroupRing N' 0).map evK ≠ ⊤
      rw [hmap_bot]
      exact bot_ne_top
    apply hns
    refine ⟨fun a b ↦ ?_⟩
    suffices h0 : ∀ z : K_frac ⊗[Ψ.charGroupRing] N', z = 0 by rw [h0 a, h0 b]
    intro z
    have h1 := congrArg ((Nat.card N' : K_frac)⁻¹ • ·) (smul_card_eq_zero_tensor z)
    rwa [smul_zero, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hcard_N'_pos.ne'),
      one_smul] at h1
  obtain ⟨u, hu_eq⟩ := Ideal.mem_span_singleton.mp (hle_N' (by rw [hfitt_det]; exact Submodule.subset_span rfl))
  have hcard_N' := Set.charGroupRing.card_module_of_fittingIdeal_eq_span hG_ne0 hP' hdet_nzd hfitt_det
  have hα_mem : α ∈ Ψ := rfl
  have hΨ_uniq : ∀ ψ : Ψ, ψ = ⟨α, hα_mem⟩ := fun ψ ↦
    Subtype.ext (MonoidHom.ext fun g ↦ DFunLike.congr_fun ψ.2 ⟨g, trivial⟩)
  have hθ_eq : θ = Set.charGroupRing.proj Ψ (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) Θ) := by
    dsimp only [θ, eR, chiComponentEquivCharGroupRing]
    rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G) (MonoidAlgebra O G) R,
      MonoidAlgebra.algebraMap_def]
    rfl
  have hθ_coord : (θ : Ψ → O) ⟨α, hα_mem⟩ = α.charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) Θ) := by
    rw [hθ_eq, Set.charGroupRing.coe_proj_apply]
  have hprod_det : (∏ ψ : Ψ, (det : Ψ → O) ψ) =
      α.charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) Θ) * (u : Ψ → O) ⟨α, hα_mem⟩ := by
    rw [Finset.prod_eq_single ⟨α, hα_mem⟩ (fun ψ _ hne ↦ absurd (hΨ_uniq ψ) hne)
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
    rw [hu_eq]
    change (θ : Ψ → O) ⟨α, hα_mem⟩ * (u : Ψ → O) ⟨α, hα_mem⟩ = _
    rw [hθ_coord]
  have hle_ideal : Ideal.span {∏ ψ : Ψ, (det : Ψ → O) ψ} ≤
      Ideal.span {α.charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) Θ)} := by
    rw [hprod_det, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨(u : Ψ → O) ⟨α, hα_mem⟩, rfl⟩
  have hdvd : Nat.card (O ⧸ Ideal.span {α.charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) Θ)}) ∣
      Nat.card (O ⧸ Ideal.span {∏ ψ : Ψ, (det : Ψ → O) ψ}) :=
    ⟨_, (Submodule.card_quotient_mul_card_quotient _ _ hle_ideal).symm.trans (mul_comm _ _)⟩
  rwa [← hcard_N', ← Nat.card_congr eN.toEquiv, Nat.card_congr (Equiv.ofBijective _ hbij)] at hdvd

end Lib.BrumerStark.ClassNumber
