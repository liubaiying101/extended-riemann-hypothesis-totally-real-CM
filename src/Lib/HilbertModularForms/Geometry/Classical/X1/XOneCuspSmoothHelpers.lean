module

public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneNormModel
public import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic
import Lib.HilbertModularForms.Geometry.Classical.X1.CuspSmoothDescent
import Lib.HilbertModularForms.Geometry.Classical.X1.CuspTateDescent
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspModuli
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspSmoothBase
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.StrictHenselization.Noetherian
import TauCeti.RingTheory.StrictHenselization.ResidueField

/-!
# Strict-Henselization Tame-Cover Helpers for Cusp Charts

Packages `strictHenselization_atPrime_tame_covers` and `exists_smooth_open_of_mem_cusp`
cleanly for `XOneCuspSmooth`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti

namespace Lib.HilbertModularForms.Geometry.Classical.X1

private lemma isIntegralClosure_tensor_congr {R A A' B Sf : Type} [CommRing R] [CommRing A]
    [CommRing A'] [Algebra R A] [Algebra R A'] [CommRing B] [Algebra R B] [CommRing Sf]
    [Algebra R Sf] [Algebra B Sf] [IsScalarTower R B Sf]
    (e : A ≃ₐ[R] A')
    [Algebra (TensorProduct R A B) (TensorProduct R A Sf)]
    [Algebra (TensorProduct R A' B) (TensorProduct R A' Sf)]
    (h1 : ∀ a b, algebraMap (TensorProduct R A B) (TensorProduct R A Sf) (a ⊗ₜ[R] b) =
      a ⊗ₜ[R] algebraMap B Sf b)
    (h2 : ∀ a b, algebraMap (TensorProduct R A' B) (TensorProduct R A' Sf) (a ⊗ₜ[R] b) =
      a ⊗ₜ[R] algebraMap B Sf b)
    [IsIntegralClosure (TensorProduct R A B) A (TensorProduct R A Sf)] :
    IsIntegralClosure (TensorProduct R A' B) A' (TensorProduct R A' Sf) := by
  let eC : TensorProduct R A B ≃ₐ[R] TensorProduct R A' B :=
    Algebra.TensorProduct.congr e AlgEquiv.refl
  let eS : TensorProduct R A Sf ≃ₐ[R] TensorProduct R A' Sf :=
    Algebra.TensorProduct.congr e AlgEquiv.refl
  have hcomm : ∀ x : TensorProduct R A B,
      eS (algebraMap (TensorProduct R A B) (TensorProduct R A Sf) x) =
        algebraMap (TensorProduct R A' B) (TensorProduct R A' Sf) (eC x) := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [eC, eS, h1, h2]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  refine ⟨?_, fun {x} ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · intro x y hxy
    obtain ⟨x₀, rfl⟩ := eC.surjective x
    obtain ⟨y₀, rfl⟩ := eC.surjective y
    congr 1
    apply IsIntegralClosure.algebraMap_injective (TensorProduct R A B) A (TensorProduct R A Sf)
    apply eS.injective
    rw [hcomm, hcomm, hxy]
  · have hx' : IsIntegral A (eS.symm x) := by
      have he_eq : eS.symm.toRingHom.comp (algebraMap A' (TensorProduct R A' Sf)) =
          (algebraMap A (TensorProduct R A Sf)).comp e.symm.toRingHom := by
        ext a; simp [eS, Algebra.TensorProduct.algebraMap_apply]
      obtain ⟨p, hp_monic, hp_eval⟩ := hx
      refine ⟨p.map e.symm.toRingHom, hp_monic.map _, ?_⟩
      have hp_eq := Polynomial.hom_eval₂ p (algebraMap A' (TensorProduct R A' Sf))
        eS.symm.toRingEquiv.toRingHom x
      rw [he_eq] at hp_eq
      rw [Polynomial.eval₂_map]
      change Polynomial.eval₂ ((algebraMap A (TensorProduct R A Sf)).comp e.symm.toRingEquiv.toRingHom)
        (eS.symm.toRingEquiv.toRingHom x) p = 0
      rw [← hp_eq, hp_eval, map_zero]
    obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := TensorProduct R A B)).mp hx'
    refine ⟨eC y, ?_⟩
    rw [← hcomm, hy, eS.apply_symm_apply]
  · rintro ⟨y, rfl⟩
    obtain ⟨y₀, rfl⟩ := eC.surjective y
    rw [← hcomm]
    have hy₀ : IsIntegral A (algebraMap (TensorProduct R A B) (TensorProduct R A Sf) y₀) :=
      (IsIntegralClosure.isIntegral_iff (A := TensorProduct R A B) (R := A)
        (B := TensorProduct R A Sf)).mpr ⟨y₀, rfl⟩
    have he_eq : eS.toRingHom.comp (algebraMap A (TensorProduct R A Sf)) =
        (algebraMap A' (TensorProduct R A' Sf)).comp e.toRingHom := by
      ext a; simp [eS, Algebra.TensorProduct.algebraMap_apply]
    obtain ⟨p, hp_monic, hp_eval⟩ := hy₀
    refine ⟨p.map e.toRingHom, hp_monic.map _, ?_⟩
    have hp_eq := Polynomial.hom_eval₂ p (algebraMap A (TensorProduct R A Sf))
      eS.toRingEquiv.toRingHom ((algebraMap (TensorProduct R A B) (TensorProduct R A Sf)) y₀)
    rw [he_eq] at hp_eq
    rw [Polynomial.eval₂_map]
    change Polynomial.eval₂ ((algebraMap A' (TensorProduct R A' Sf)).comp e.toRingEquiv.toRingHom)
      (eS.toRingEquiv.toRingHom ((algebraMap (TensorProduct R A B) (TensorProduct R A Sf)) y₀)) p = 0
    rw [← hp_eq, hp_eval, map_zero]

private lemma strictHenselization_atPrime_cover_sh (O R Rf B : Type)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [Algebra O R]
    [CommRing Rf] [Algebra R Rf] [Algebra O Rf] [IsScalarTower O R Rf]
    (f : R) [IsLocalization.Away f Rf] (hf_ne : f ≠ 0)
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) (hM'_ge5 : 5 ≤ M')
    (e_loc : yOneFiveRing O ≃ₐ[O] Rf)
    (E₀ : WeierstrassCurve R) (C_var : WeierstrassCurve.VariableChange Rf)
    (hCE₀ : C_var • (WeierstrassCurve.tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).map
      e_loc.toRingHom = E₀.map (algebraMap R Rf))
    [CommRing B] [Algebra O B] [Algebra R B] [IsScalarTower O R B]
    [Algebra R (yOneBaseRing O M')] [Algebra Rf (yOneBaseRing O M')] [Algebra B (yOneBaseRing O M')]
    [IsScalarTower R Rf (yOneBaseRing O M')] [IsScalarTower R B (yOneBaseRing O M')]
    [Algebra.Etale Rf (yOneBaseRing O M')] [Module.Finite Rf (yOneBaseRing O M')]
    [IsIntegralClosure B R (yOneBaseRing O M')]
    (hR_compat : ∀ r : R, algebraMap R (yOneBaseRing O M') r =
      yOneFiveToYOneRingHom O h5M hM' (e_loc.symm (algebraMap R Rf r)))
    {w : ℕ} (hw : 1 ≤ w)
    (h_atPrime : ∀ (𝔭 : Ideal R) [𝔭.IsPrime], f ∈ 𝔭 →
      IsRegularLocalRing (Localization.AtPrime 𝔭) ∧
        1 ≤ ringKrullDim (Localization.AtPrime 𝔭) ∧
          ringKrullDim (Localization.AtPrime 𝔭) ≤ 2 ∧
            IsRegularRing (Localization.AtPrime 𝔭 ⧸
              Ideal.span {algebraMap R (Localization.AtPrime 𝔭) f}) ∧
              CharZero (Localization.AtPrime 𝔭 ⧸
                Ideal.span {algebraMap R (Localization.AtPrime 𝔭) f}) ∧
                IsUnit (algebraMap R (Localization.AtPrime 𝔭) E₀.c₄) ∧
                  IsUnit (algebraMap R (Localization.AtPrime 𝔭) E₀.c₆) ∧
                    ∃ u : (Localization.AtPrime 𝔭)ˣ,
                      algebraMap R (Localization.AtPrime 𝔭) E₀.Δ =
                        ↑u * (algebraMap R (Localization.AtPrime 𝔭) f) ^ w)
    (𝔭 : Ideal R) [𝔭.IsMaximal] (hf𝔭 : f ∈ 𝔭)
    (Ω : Type) [Field Ω] [Algebra R Ω] [Algebra (R ⧸ 𝔭) Ω] [IsScalarTower R (R ⧸ 𝔭) Ω]
    [Algebra (Localization.AtPrime 𝔭) Ω]
    [Algebra (IsLocalRing.ResidueField (Localization.AtPrime 𝔭)) Ω]
    [IsScalarTower (Localization.AtPrime 𝔭) (IsLocalRing.ResidueField (Localization.AtPrime 𝔭)) Ω]
    [IsSepClosure (IsLocalRing.ResidueField (Localization.AtPrime 𝔭)) Ω]
    [IsLocalHom (algebraMap (Localization.AtPrime 𝔭) Ω)]
    [Algebra R ↑(StrictHenselization.algebra (Localization.AtPrime 𝔭) Ω)]
    [IsScalarTower R (Localization.AtPrime 𝔭)
      ↑(StrictHenselization.algebra (Localization.AtPrime 𝔭) Ω)]
    (e_sh : ↑(StrictHenselization.algebra R Ω) ≃ₐ[R]
      ↑(StrictHenselization.algebra (Localization.AtPrime 𝔭) Ω)) :
    let L := Localization.AtPrime 𝔭
    let A_sh := ↑(StrictHenselization.algebra L Ω)
    IsFiniteProductOfStandardTameCovers A_sh (TensorProduct R A_sh B) (algebraMap R A_sh f) := by
  intro L A_sh
  let _ : Algebra O A_sh := ((algebraMap R A_sh).comp (algebraMap O R)).toAlgebra
  obtain ⟨hreg_L, hdim1_L, hdim2_L, hreg_qL, hchar_qL, hc4_L, hc6_L, u_L, hΔ_L⟩ := h_atPrime 𝔭 hf𝔭
  have _ : IsDomain L := inferInstance
  have hf₀_mem : algebraMap R L f ∈ IsLocalRing.maximalIdeal L := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 L]
    exact Ideal.mem_map_of_mem _ hf𝔭
  have hf₀_ne : algebraMap R L f ≠ 0 := by
    intro h0; exact hf_ne (IsLocalization.injective L (𝔭.primeCompl_le_nonZeroDivisors)
      (by simpa using h0))
  obtain ⟨hreg_qA, hchar_qA, hnzd_A⟩ :=
    quot_isRegularRing_strictHenselization L Ω hf₀_mem hf₀_ne hreg_qL hchar_qL
  rw [← IsScalarTower.algebraMap_apply R L A_sh] at hreg_qA hchar_qA hnzd_A
  have _ : HenselianLocalRing A_sh := StrictHenselization.henselianLocalRing L Ω
  have _ : IsSepClosed (IsLocalRing.ResidueField A_sh) :=
    StrictHenselization.isSepClosed_residueField_strictHenselization L Ω
  have _ : IsNoetherianRing A_sh := StrictHenselization.isNoetherianRing L Ω
  have hreg_A : IsRegularLocalRing A_sh :=
    IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq (StrictHenselization.maximalIdeal_eq_map L Ω).symm
  have hdim_eq : ringKrullDim A_sh = ringKrullDim L :=
    TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq
      (StrictHenselization.maximalIdeal_eq_map L Ω).symm
  have hdim1_A : 1 ≤ ringKrullDim A_sh := hdim_eq ▸ hdim1_L
  have hdim2_A : ringKrullDim A_sh ≤ 2 := hdim_eq ▸ hdim2_L
  have hf_mem_A : algebraMap R A_sh f ∈ IsLocalRing.maximalIdeal A_sh := by
    rw [IsScalarTower.algebraMap_apply R L A_sh, StrictHenselization.maximalIdeal_eq_map L Ω]
    exact Ideal.mem_map_of_mem _ hf₀_mem
  have hM'_unit_A : IsUnit (M' : A_sh) := by
    rw [(map_natCast (algebraMap O A_sh) M').symm]
    exact hM'.map _
  let E_sh := E₀.map (algebraMap R A_sh)
  have hc4_A : IsUnit E_sh.c₄ := by
    have : E_sh.c₄ = algebraMap L A_sh (algebraMap R L E₀.c₄) := by
      rw [← IsScalarTower.algebraMap_apply R L A_sh, WeierstrassCurve.map_c₄]
    rw [this]; exact hc4_L.map _
  have hc6_A : IsUnit E_sh.c₆ := by
    have : E_sh.c₆ = algebraMap L A_sh (algebraMap R L E₀.c₆) := by
      rw [← IsScalarTower.algebraMap_apply R L A_sh, WeierstrassCurve.map_c₆]
    rw [this]; exact hc6_L.map _
  have hΔ_A : E_sh.Δ = ↑(Units.map (algebraMap L A_sh).toMonoidHom u_L) * (algebraMap R A_sh f) ^ w := by
    rw [WeierstrassCurve.map_Δ, IsScalarTower.algebraMap_apply R L A_sh, hΔ_L, map_mul, map_pow,
      ← IsScalarTower.algebraMap_apply R L A_sh, Units.coe_map]
    rfl
  let Af := TensorProduct R A_sh Rf
  let Sf := TensorProduct R A_sh (yOneBaseRing O M')
  let C := TensorProduct R A_sh B
  let φ_AfSf : Af →ₐ[A_sh] Sf :=
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
      ((Algebra.TensorProduct.includeRight (R := R) (A := A_sh) (B := yOneBaseRing O M')).comp
        (IsScalarTower.toAlgHom R Rf (yOneBaseRing O M'))) (fun _ _ ↦ Commute.all _ _)
  let _ : Algebra Af Sf := φ_AfSf.toRingHom.toAlgebra
  let φ_CSf_R : C →ₐ[R] Sf :=
    Algebra.TensorProduct.map (AlgHom.id R A_sh) (IsScalarTower.toAlgHom R B (yOneBaseRing O M'))
  let φ_CSf : C →ₐ[A_sh] Sf :=
    { toRingHom := φ_CSf_R.toRingHom
      commutes' := fun a ↦ by
        change φ_CSf_R (a ⊗ₜ[R] 1) = a ⊗ₜ[R] 1
        dsimp only [φ_CSf_R]; rw [Algebra.TensorProduct.map_tmul]; simp }
  let _ : Algebra C Sf := φ_CSf.toRingHom.toAlgebra
  have _ : IsScalarTower A_sh C Sf := IsScalarTower.of_algebraMap_eq' φ_CSf.comp_algebraMap.symm
  obtain ⟨hst_AfSf, hEt_AfSf, hFin_AfSf⟩ :=
    tensor_etale_finite (R := R) (A := A_sh) (Rf := Rf) (Sf := yOneBaseRing O M')
  have hcompat : ∀ (d : A_sh) (b : B),
      algebraMap C Sf (d ⊗ₜ[R] b) = d ⊗ₜ[R] algebraMap B (yOneBaseRing O M') b := fun d b ↦ by
    change φ_CSf_R (d ⊗ₜ[R] b) = _
    dsimp only [φ_CSf_R]; rw [Algebra.TensorProduct.map_tmul]; rfl
  let A_R := ↑(StrictHenselization.algebra R Ω)
  let C_R := TensorProduct R A_R B
  let Sf_R := TensorProduct R A_R (yOneBaseRing O M')
  let φ_CR_R : C_R →ₐ[R] Sf_R :=
    Algebra.TensorProduct.map (AlgHom.id R A_R) (IsScalarTower.toAlgHom R B (yOneBaseRing O M'))
  let φ_CR : C_R →ₐ[A_R] Sf_R :=
    { toRingHom := φ_CR_R.toRingHom
      commutes' := fun a ↦ by
        change φ_CR_R (a ⊗ₜ[R] 1) = a ⊗ₜ[R] 1
        dsimp only [φ_CR_R]; rw [Algebra.TensorProduct.map_tmul]; simp }
  let _ : Algebra C_R Sf_R := φ_CR.toRingHom.toAlgebra
  have _ : IsScalarTower A_R C_R Sf_R := IsScalarTower.of_algebraMap_eq' φ_CR.comp_algebraMap.symm
  have hcompat_R : ∀ (d : A_R) (b : B),
      algebraMap C_R Sf_R (d ⊗ₜ[R] b) = d ⊗ₜ[R] algebraMap B (yOneBaseRing O M') b := fun d b ↦ by
    change φ_CR_R (d ⊗ₜ[R] b) = _
    dsimp only [φ_CR_R]; rw [Algebra.TensorProduct.map_tmul]; rfl
  have _ : IsIntegralClosure C_R A_R Sf_R :=
    isIntegralClosure_strictHenselization_tensor (R := R) (Ω := Ω) (Sf := yOneBaseRing O M')
      (B := B) hcompat_R
  have _ : IsIntegralClosure C A_sh Sf :=
    isIntegralClosure_tensor_congr e_sh hcompat_R hcompat
  exact isFiniteProductOfStandardTameCovers_of_cusp_tate A_sh hdim1_A hdim2_A hf_mem_A hnzd_A hchar_qA
    M' hM'_ge5 hM'_unit_A E_sh hc4_A hc6_A (Units.map (algebraMap L A_sh).toMonoidHom u_L) hw hΔ_A
    Af Sf (fun K _ _ Ω' _ _ _ _ _ g htors ↦
      cusp_hmod_of_equiv O R Rf f h5M hM' e_loc E₀ C_var hCE₀ hR_compat A_sh K Ω' g
        (fun P ↦ let ⟨Q, hQ⟩ := htors P; ⟨Q.1, hQ⟩))

theorem strictHenselization_atPrime_tame_covers (O R Rf B : Type)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [Algebra O R]
    [CommRing Rf] [Algebra R Rf] [Algebra O Rf] [IsScalarTower O R Rf]
    (f : R) [IsLocalization.Away f Rf] (hf_ne : f ≠ 0)
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) (hM'_ge5 : 5 ≤ M')
    (e_loc : yOneFiveRing O ≃ₐ[O] Rf)
    (E₀ : WeierstrassCurve R) (C_var : WeierstrassCurve.VariableChange Rf)
    (hCE₀ : C_var • (WeierstrassCurve.tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).map
      e_loc.toRingHom = E₀.map (algebraMap R Rf))
    [CommRing B] [Algebra O B] [Algebra R B] [IsScalarTower O R B] [Module.Finite R B]
    [LocallyOfFinitePresentation (Spec.algebraMap O B)]
    [Algebra R (yOneBaseRing O M')] [Algebra Rf (yOneBaseRing O M')] [Algebra B (yOneBaseRing O M')]
    [IsScalarTower R Rf (yOneBaseRing O M')] [IsScalarTower R B (yOneBaseRing O M')]
    [Algebra.Etale Rf (yOneBaseRing O M')] [Module.Finite Rf (yOneBaseRing O M')]
    [IsIntegralClosure B R (yOneBaseRing O M')]
    (hR_compat : ∀ r : R, algebraMap R (yOneBaseRing O M') r =
      yOneFiveToYOneRingHom O h5M hM' (e_loc.symm (algebraMap R Rf r)))
    {w : ℕ} (hw : 1 ≤ w)
    (h_atPrime : ∀ (𝔭 : Ideal R) [𝔭.IsPrime], f ∈ 𝔭 →
      IsRegularLocalRing (Localization.AtPrime 𝔭) ∧
        1 ≤ ringKrullDim (Localization.AtPrime 𝔭) ∧
          ringKrullDim (Localization.AtPrime 𝔭) ≤ 2 ∧
            IsRegularRing (Localization.AtPrime 𝔭 ⧸
              Ideal.span {algebraMap R (Localization.AtPrime 𝔭) f}) ∧
              CharZero (Localization.AtPrime 𝔭 ⧸
                Ideal.span {algebraMap R (Localization.AtPrime 𝔭) f}) ∧
                IsUnit (algebraMap R (Localization.AtPrime 𝔭) E₀.c₄) ∧
                  IsUnit (algebraMap R (Localization.AtPrime 𝔭) E₀.c₆) ∧
                    ∃ u : (Localization.AtPrime 𝔭)ˣ,
                      algebraMap R (Localization.AtPrime 𝔭) E₀.Δ =
                        ↑u * (algebraMap R (Localization.AtPrime 𝔭) f) ^ w)
    (h_tame : ∀ (E₁ : Type) [CommRing E₁] [Algebra O E₁] [Algebra R E₁] [IsScalarTower O R E₁]
      [Algebra.Etale R E₁] (e : ℕ), 1 ≤ e → IsUnit (e : E₁) →
        Smooth (Spec.algebraMap O (standardTameCover E₁ (algebraMap R E₁ f) e)))
    (𝔭 : Ideal R) [𝔭.IsMaximal] (hf𝔭 : f ∈ 𝔭) :
    ∃ U : (Spec ↧B).Opens, (∀ q : PrimeSpectrum B, Ideal.under R q.asIdeal = 𝔭 → q ∈ U) ∧
      Smooth (U.ι ≫ Spec.algebraMap O B) := by
  let L := Localization.AtPrime 𝔭
  let Ω := SeparableClosure (IsLocalRing.ResidueField L)
  let e_res : (R ⧸ 𝔭) ≃ₐ[R] IsLocalRing.ResidueField L :=
    IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔭 L
  let _ : Field (R ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  let _ : Algebra (R ⧸ 𝔭) Ω := ((algebraMap (IsLocalRing.ResidueField L) Ω).comp e_res.toRingHom).toAlgebra
  let _ : Algebra L Ω := ((algebraMap (IsLocalRing.ResidueField L) Ω).comp (IsLocalRing.residue L)).toAlgebra
  let _ : IsScalarTower L (IsLocalRing.ResidueField L) Ω := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let _ : Algebra R Ω := ((algebraMap L Ω).comp (algebraMap R L)).toAlgebra
  let _ : IsScalarTower R L Ω := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let _ : IsScalarTower R (R ⧸ 𝔭) Ω := IsScalarTower.of_algebraMap_eq (fun r ↦ by
    change algebraMap (IsLocalRing.ResidueField L) Ω (e_res (Ideal.Quotient.mk 𝔭 r)) =
      algebraMap (IsLocalRing.ResidueField L) Ω (IsLocalRing.residue L (algebraMap R L r))
    congr 1)
  let _ : Algebra.IsSeparable (R ⧸ 𝔭) Ω := by
    have hcomp : (algebraMap (R ⧸ 𝔭) Ω).comp e_res.symm.toRingHom =
        (RingHom.id Ω).comp (algebraMap (IsLocalRing.ResidueField L) Ω) :=
      RingHom.ext fun x ↦ by
        change algebraMap (IsLocalRing.ResidueField L) Ω (e_res (e_res.symm x)) =
          algebraMap (IsLocalRing.ResidueField L) Ω x
        rw [AlgEquiv.apply_symm_apply]
    exact Algebra.IsSeparable.of_equiv_equiv e_res.symm.toRingEquiv (RingEquiv.refl Ω) hcomp
  let _ : IsLocalHom (algebraMap L Ω) := ⟨fun x hx ↦ by
    by_contra hnx
    have h0 : (IsLocalRing.residue L) x = 0 :=
      (IsLocalRing.residue_eq_zero_iff x).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnx)
    have h0Ω : algebraMap L Ω x = 0 := by
      change algebraMap (IsLocalRing.ResidueField L) Ω (IsLocalRing.residue L x) = 0
      rw [h0, map_zero]
    rw [h0Ω] at hx; exact not_isUnit_zero hx⟩
  let A := ↑(StrictHenselization.algebra R Ω)
  let A_sh := ↑(StrictHenselization.algebra L Ω)
  let _ : Algebra R A_sh := ((algebraMap L A_sh).comp (algebraMap R L)).toAlgebra
  let _ : IsScalarTower R L A_sh := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let e_sh : A ≃ₐ[R] A_sh := strictHenselization_equiv_atPrime 𝔭
  have h_sh_L := strictHenselization_atPrime_cover_sh O R Rf B f hf_ne h5M hM' hM'_ge5 e_loc
    E₀ C_var hCE₀ hR_compat hw h_atPrime 𝔭 hf𝔭 Ω e_sh
  let _ : Algebra A_sh A := e_sh.symm.toRingHom.toAlgebra
  let _ : IsScalarTower R A_sh A := IsScalarTower.of_algebraMap_eq (fun r ↦ by
    change algebraMap R A r = e_sh.symm (algebraMap R A_sh r)
    exact (e_sh.symm.commutes r).symm)
  have h_sh_bc := IsFiniteProductOfStandardTameCovers.baseChange A h_sh_L
  rw [show (algebraMap A_sh A) (algebraMap R A_sh f) = algebraMap R A f from
    (e_sh.symm.commutes f)] at h_sh_bc
  have h_sh : IsFiniteProductOfStandardTameCovers A (TensorProduct R A B) (algebraMap R A f) :=
    IsFiniteProductOfStandardTameCovers.of_algEquiv h_sh_bc
      (Algebra.TensorProduct.cancelBaseChange R A_sh A A B)
  exact exists_smooth_cusp_open_neighborhood 𝔭 h_sh h_tame

theorem exists_smooth_open_of_mem_cusp {O R B : Type} [CommRing O] [CommRing R] [CommRing B]
    [Algebra O R] [Algebra O B] [Algebra R B] [Module.Finite R B] (f : R)
    (hcov : ∀ (𝔭 : Ideal R) [𝔭.IsMaximal], f ∈ 𝔭 →
      ∃ U : (Spec ↧B).Opens, (∀ q : PrimeSpectrum B, Ideal.under R q.asIdeal = 𝔭 → q ∈ U) ∧
        Smooth (U.ι ≫ Spec.algebraMap O B))
    (q : PrimeSpectrum B) (hqf : f ∈ q.asIdeal.comap (algebraMap R B)) :
    ∃ U : (Spec ↧B).Opens, q ∈ U ∧ Smooth (U.ι ≫ Spec.algebraMap O B) := by
  let p : Ideal R := q.asIdeal.comap (algebraMap R B)
  have hp_ne : p ≠ ⊤ := Ideal.comap_ne_top (algebraMap R B) q.isPrime.ne_top
  obtain ⟨𝔪, h𝔪_max, hp_le⟩ := Ideal.exists_le_maximal p hp_ne
  have hf𝔪 : f ∈ 𝔪 := hp_le hqf
  obtain ⟨q', hqq', hq'_prime, hq'_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral 𝔪 q.asIdeal hp_le
  obtain ⟨U, hU_mem, hU_smooth⟩ := hcov 𝔪 hf𝔪
  refine ⟨U, ?_, hU_smooth⟩
  have hq'U : (⟨q', hq'_prime⟩ : PrimeSpectrum B) ∈ U := hU_mem ⟨q', hq'_prime⟩ hq'_under
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isOpen_iff _).mp U.isOpen
  have hnot : (⟨q', hq'_prime⟩ : PrimeSpectrum B) ∉ PrimeSpectrum.zeroLocus s := by
    rw [← hs]; exact Set.notMem_compl_iff.mpr hq'U
  rw [PrimeSpectrum.mem_zeroLocus] at hnot
  obtain ⟨g, hgs, hgq'⟩ := Set.not_subset.mp hnot
  have hq_not : q ∉ PrimeSpectrum.zeroLocus s := by
    rw [PrimeSpectrum.mem_zeroLocus]
    intro hle; exact hgq' (hqq' (hle hgs))
  rw [← hs] at hq_not
  exact Set.notMem_compl_iff.mp hq_not

end Lib.HilbertModularForms.Geometry.Classical.X1
