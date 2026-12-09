module

public import Lib.BrumerStark.DyadicRibet.Cor72Algebra
public import Lib.BrumerStark.DyadicRibet.Cor72CocycleDescentHelper1
import Lib.BrumerStark.DyadicRibet.Cor72CocycleDescentHelper2
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport

/-!
# Helper part 3 for `Cor72CocycleDescent`
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative Matrix

namespace Lib.BrumerStark.DyadicRibet

namespace Cor72CocycleDescentHelper

section DescentTheorems

open scoped Pointwise

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DyadicData F H} {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)}

/-- **BS2 Cor. 7.2 (`L531–532`)**: applying `RW.cocycleHom` to `κ̄` on `L = fixedFieldOf kerKappaBarAux`
yields a surjective `R`-linear map `R ⊗_{ℤ[G]} ∇ ↠ M` for any `NBarSharp`-equivalent `M`. -/
theorem exists_surj_nabla_to_M (E : DyadicCongruenceDatum F H D Θ_sharp)
    [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]
    {G : DyadicGaloisRepDatum E} {v₀ : DyadicPlaceIdx D}
    (RW : RitterWeissDatum₂ F H D.S D.T)
    (Drib : IndistinguishableRibetDatum E.Hecke (dyadicEisensteinIdeal E) G.ρ
      (dyadicCycChar E) (dyadicTautChar E) dyadicDecompGroup v₀)
    (M : Type) [AddCommGroup M]
    [Module (dyadicHiRingOver F H E.O₀ D.τ) M]
    [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) M]
    [IsScalarTower (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRingOver F H E.O₀ D.τ) M]
    (e : NBar E Drib ≃+ M)
    (he_smul : ∀ (r : dyadicHiRingOver F H E.O₀ D.τ) (x : NBar E Drib),
      r • e x = e ((algebraMap (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke
        (dyadicHiRingInvolution F H E.O₀ D.τ r)) • x)) :
    ∃ f : dyadicHiRingOver F H E.O₀ D.τ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla →ₗ[
        dyadicHiRingOver F H E.O₀ D.τ] M,
      Function.Surjective f := by
  classical
  let _ := ‹Algebra F New.Ω›; let _ := ‹Algebra H New.Ω›; let _ := ‹IsScalarTower F H New.Ω›
  have single_smul_e : ∀ (g : Gal(New.Ω/F)) (n : Drib.N),
      (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ) •
          e (Submodule.Quotient.mk n)) =
        e (Submodule.Quotient.mk ((((dyadicTautChar E g)⁻¹ : E.Heckeˣ) : E.Hecke) • n)) := by
    intro g n
    rw [← IsScalarTower.algebraMap_smul (dyadicHiRingOver F H E.O₀ D.τ), he_smul,
      dyadicHiRingInvolution_algebraMap, groupRingInvolution_single]
    rfl
  have e_kappaBarVal_cocycle : ∀ (g h : Gal(New.Ω/F)),
      e (kappaBarVal E Drib (g * h)) = e (kappaBarVal E Drib g) +
        MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ) •
          e (kappaBarVal E Drib h) := by
    intro g h
    rw [kappaBarVal_cocycle, map_add]
    congr 1
    dsimp only [kappaBarVal]
    rw [← Submodule.Quotient.mk_smul]
    exact (single_smul_e g (ribetCocycle G.ρ (dyadicTautChar E) Drib.lam h)).symm
  let U := kerKappaBarAux E Drib
  obtain ⟨hU_open, hU_normal⟩ := isOpen_and_normal_kerKappaBarAux E Drib
  have _ : Fact (IsOpen (U : Set Gal(New.Ω/F))) := ⟨hU_open⟩
  let L := New.fixedFieldOf U
  let _ : Algebra H L := RingHom.toAlgebra
    { toFun := fun x ↦ ⟨algebraMap H New.Ω x, fun ⟨σ, hσ⟩ ↦ by
        change σ (algebraMap H New.Ω x) = algebraMap H New.Ω x
        rw [← AlgEquiv.restrictNormal_commutes σ H x]
        change algebraMap H New.Ω (AlgEquiv.restrictNormalHom H σ x) = algebraMap H New.Ω x
        rw [hσ.1]; rfl⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have _ : IsScalarTower F H L := IsScalarTower.of_algebraMap_eq fun x ↦
    Subtype.ext (IsScalarTower.algebraMap_apply F H New.Ω x)
  have _ : IsScalarTower H L New.Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower F L New.Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsGalois F L :=
    { to_normal := IntermediateField.normal_iff_forall_map_le'.mpr
        ((New.toAlgAut_surjective Gal(New.Ω/F)).forall.mpr fun g ↦
          Set.image_subset_iff.mpr fun y hy ⟨u, hu⟩ ↦ by
            change u (g y) = g y
            have h := hy ⟨g⁻¹ * u * g, hU_normal.conj_mem' u hu g⟩
            change g⁻¹ (u (g y)) = y at h
            have h' : g (g.symm (u (g y))) = g y := congrArg g h
            rwa [g.apply_symm_apply] at h') }
  have hκ_eq_of_eqOn : ∀ {σ τ : Gal(New.Ω/F)}, (∀ y : L, σ (y : New.Ω) = τ (y : New.Ω)) →
      e (kappaBarVal E Drib σ) = e (kappaBarVal E Drib τ) := fun {σ τ} heq ↦ by
    have hk : σ⁻¹ * τ ∈ U := by
      rw [← New.fixingSubgroup_fixedFieldOf (Γ := Gal(New.Ω/F)) (K := F) U,
        _root_.mem_fixingSubgroup_iff]
      intro a ha; change σ⁻¹ (τ a) = a; rw [← heq ⟨a, ha⟩]; exact σ.symm_apply_apply a
    have hmul := e_kappaBarVal_cocycle σ (σ⁻¹ * τ)
    rw [mul_inv_cancel_left, hk.2, map_zero, smul_zero, add_zero] at hmul; exact hmul.symm
  let κ : (L ≃ₐ[F] L) → M := fun σ ↦ e (kappaBarVal E Drib (σ.liftNormal New.Ω))
  have hκ_res : ∀ g : Gal(New.Ω/F), κ (AlgEquiv.restrictNormalHom L g) = e (kappaBarVal E Drib g) :=
    fun g ↦ hκ_eq_of_eqOn fun y ↦ (AlgEquiv.liftNormal_commutes (AlgEquiv.restrictNormalHom L g)
      New.Ω y).trans (AlgEquiv.restrictNormal_commutes g L y)
  have hres_H : ∀ σ : L ≃ₐ[F] L,
      AlgEquiv.restrictNormalHom H (σ.liftNormal New.Ω) = AlgEquiv.restrictNormalHom H σ :=
    fun σ ↦ AlgEquiv.ext fun x ↦ (algebraMap H New.Ω).injective (by
      change algebraMap H New.Ω ((σ.liftNormal New.Ω).restrictNormal H x) =
        algebraMap H New.Ω (σ.restrictNormal H x)
      rw [AlgEquiv.restrictNormal_commutes, IsScalarTower.algebraMap_apply H L New.Ω,
        AlgEquiv.liftNormal_commutes, ← AlgEquiv.restrictNormal_commutes σ H x,
        ← IsScalarTower.algebraMap_apply H L New.Ω])
  have hκ_mul : ∀ σ τ : L ≃ₐ[F] L, κ (σ * τ) =
      κ σ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) • κ τ := fun σ τ ↦ by
    have hlift : κ (σ * τ) = e (kappaBarVal E Drib (σ.liftNormal New.Ω * τ.liftNormal New.Ω)) :=
      hκ_eq_of_eqOn fun y ↦ by
        change ((σ * τ).liftNormal New.Ω) (algebraMap L New.Ω y) =
          (σ.liftNormal New.Ω) ((τ.liftNormal New.Ω) (algebraMap L New.Ω y))
        rw [AlgEquiv.liftNormal_commutes, AlgEquiv.mul_apply, AlgEquiv.liftNormal_commutes,
          AlgEquiv.liftNormal_commutes]
    rw [hlift, e_kappaBarVal_cocycle, hres_H]
  let placeL (v : DyadicPlaceIdx D) : HeightOneSpectrum (𝓞 L) :=
    ((dyadicChosenPlace_isPlaceOver v).exists_above (L := L)).choose
  have hAQ (v : DyadicPlaceIdx D) : New.IsPlaceOver (dyadicChosenPlace v) (placeL v) :=
    ((dyadicChosenPlace_isPlaceOver v).exists_above (L := L)).choose_spec.1
  have hbelow (v : DyadicPlaceIdx D) : New.FinPlace.below F (placeL v) = v.1 :=
    ((dyadicChosenPlace_isPlaceOver v).exists_above (L := L)).choose_spec.2
  let wt : HeightOneSpectrum (𝓞 F) → Ideal (𝓞 L) :=
    fun v ↦ if hv : v ∈ D.S then (placeL ⟨v, hv⟩).asIdeal else ⊥
  let x : HeightOneSpectrum (𝓞 F) → M :=
    fun v ↦ if hv : v ∈ D.S then e (Submodule.Quotient.mk (Drib.y ⟨v, hv⟩)) else 0
  have hlift_dec : ∀ (v : DyadicPlaceIdx D) (g : L ≃ₐ[F] L),
      IsInDecompGroup g (placeL v).asIdeal →
      ∃ gtilde ∈ dyadicDecompGroup v, AlgEquiv.restrictNormalHom L gtilde = g := by
    intro v g hg
    obtain ⟨g₀, hg₀⟩ := (AlgEquiv.restrictNormalHom_surjective New.Ω :
      Function.Surjective (AlgEquiv.restrictNormalHom (F := F) (K₁ := New.Ω) L)) g
    have hg0A : New.IsPlaceOver (g₀ • dyadicChosenPlace v) (placeL v) := fun y ↦ by
      have hcomm : g₀⁻¹ • algebraMap L New.Ω (y : L) =
          algebraMap L New.Ω ((RingOfIntegers.mapRingEquiv g⁻¹.toRingEquiv y : 𝓞 L) : L) := by
        apply g₀.injective
        change (g₀ * g₀⁻¹) (algebraMap L New.Ω (y : L)) = g₀ (algebraMap L New.Ω (g⁻¹ (y : L)))
        rw [mul_inv_cancel, AlgEquiv.one_apply,
          ← AlgEquiv.restrictNormal_commutes g₀ L (g⁻¹ (y : L))]
        change algebraMap L New.Ω (y : L) =
          algebraMap L New.Ω ((AlgEquiv.restrictNormalHom L g₀) (g⁻¹ (y : L)))
        rw [hg₀]; simp
      have hsm : (g₀ • dyadicChosenPlace v).valuation (algebraMap L New.Ω y) < 1 ↔
          (dyadicChosenPlace v).valuation (g₀⁻¹ • algebraMap L New.Ω y) < 1 := by
        simpa using New.smul_apply_smul_lt_one_iff g₀ (A := dyadicChosenPlace v)
          (x := g₀⁻¹ • algebraMap L New.Ω (y : L))
      rw [hsm, hcomm, hAQ v (RingOfIntegers.mapRingEquiv g⁻¹.toRingEquiv y)]
      have hg_inv_map : (RingOfIntegers.mapRingEquiv g⁻¹.toRingEquiv y) ∈ (placeL v).asIdeal ↔
          y ∈ (placeL v).asIdeal := by
        conv_rhs => rw [← hg]
        rw [Ideal.mem_map_iff_of_surjective (RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom
          (RingOfIntegers.mapRingEquiv g.toRingEquiv).surjective]
        constructor
        · intro hy; refine ⟨RingOfIntegers.mapRingEquiv g⁻¹.toRingEquiv y, hy, ?_⟩
          ext1; simp
        · rintro ⟨z, hz, hzy⟩
          have hz' : z = RingOfIntegers.mapRingEquiv g⁻¹.toRingEquiv y := by
            ext1; apply g.injective
            change g (z : L) = (g * g⁻¹) (y : L)
            rw [mul_inv_cancel, AlgEquiv.one_apply]; exact congrArg Subtype.val hzy
          rwa [hz'] at hz
      exact hg_inv_map
    obtain ⟨k, hk⟩ := hg0A.exists_smul Gal(New.Ω/L) (hAQ v)
    refine ⟨AlgEquiv.restrictScalars F k * g₀, ?_, ?_⟩
    · change (AlgEquiv.restrictScalars F k * g₀) • dyadicChosenPlace v = dyadicChosenPlace v
      rw [mul_smul]; exact hk
    · rw [map_mul, hg₀, show AlgEquiv.restrictNormalHom L (AlgEquiv.restrictScalars F k) = 1 from
        AlgEquiv.ext fun z ↦ (algebraMap L New.Ω).injective
          ((AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars F k) L z).trans
            (k.commutes z)), one_mul]
  have _ : Finite (NBar E Drib) := finite_NBar E Drib
  have _ : Finite M := Finite.of_equiv (NBar E Drib) e.toEquiv
  obtain ⟨φ, hφ_range⟩ := RW.cocycleHom M L κ v₀.1 wt x v₀.2
    (fun v hv ↦ by simp only [wt, dite_eq_left_of_eq_true (eq_true hv)]; exact ⟨(placeL ⟨v, hv⟩).isPrime,
      ⟨(congrArg HeightOneSpectrum.asIdeal (hbelow ⟨v, hv⟩)).symm⟩⟩)
    hκ_mul
    (fun g hg ↦ by
      simp only [wt, dite_eq_left_of_eq_true (eq_true v₀.2)] at hg
      obtain ⟨gtilde, hgt_dec, hgt_L⟩ := hlift_dec v₀ g hg
      rw [← hgt_L, hκ_res]
      change e (Submodule.Quotient.mk (ribetCocycle G.ρ (dyadicTautChar E) Drib.lam gtilde)) = 0
      rw [Drib.cocycle_v₀ gtilde hgt_dec, Submodule.Quotient.mk_zero, map_zero])
    (fun v hv hne g hg ↦ by
      simp only [wt, x, dite_eq_left_of_eq_true (eq_true hv)] at hg ⊢
      let v' : DyadicPlaceIdx D := ⟨v, hv⟩
      have hv'_ne : v' ≠ v₀ := fun h ↦ hne (congrArg Subtype.val h)
      obtain ⟨gtilde, hgt_dec, hgt_L⟩ := hlift_dec v' g hg
      have hgt_H : AlgEquiv.restrictNormalHom H gtilde = AlgEquiv.restrictNormalHom H g := by
        rw [← hgt_L]
        refine AlgEquiv.ext fun z ↦ (algebraMap H New.Ω).injective ?_
        change algebraMap H New.Ω (gtilde.restrictNormal H z) =
          algebraMap H New.Ω (((AlgEquiv.restrictNormalHom L gtilde).restrictNormal H) z)
        calc algebraMap H New.Ω (gtilde.restrictNormal H z)
            = gtilde (algebraMap H New.Ω z) := AlgEquiv.restrictNormal_commutes gtilde H z
          _ = gtilde (algebraMap L New.Ω (algebraMap H L z)) := by
              rw [← IsScalarTower.algebraMap_apply H L New.Ω]
          _ = algebraMap L New.Ω ((AlgEquiv.restrictNormalHom L gtilde) (algebraMap H L z)) :=
              (AlgEquiv.restrictNormal_commutes gtilde L (algebraMap H L z)).symm
          _ = algebraMap L New.Ω (algebraMap H L (((AlgEquiv.restrictNormalHom L gtilde).restrictNormal H) z)) := by
              rw [AlgEquiv.restrictNormal_commutes]
          _ = algebraMap H New.Ω (((AlgEquiv.restrictNormalHom L gtilde).restrictNormal H) z) :=
              (IsScalarTower.algebraMap_apply H L New.Ω _).symm
      nth_rw 1 [← hgt_L]
      rw [hκ_res, ← hgt_H]
      have hsm := single_smul_e gtilde (Drib.y v')
      change e (Submodule.Quotient.mk (ribetCocycle G.ρ (dyadicTautChar E) Drib.lam gtilde)) =
        MonoidAlgebra.single (AlgEquiv.restrictNormalHom H gtilde) (1 : ℤ) •
          e (Submodule.Quotient.mk (Drib.y v')) - e (Submodule.Quotient.mk (Drib.y v'))
      rw [Drib.cocycle_local v' hv'_ne gtilde hgt_dec, sub_smul, one_smul,
        Submodule.Quotient.mk_sub, map_sub, hsm, Units.val_mul, mul_smul]
      congr 1
      apply congrArg e
      simpa only [one_smul] using mk_smul_eq_of_sub_mem E (dyadicCycChar_sub_one_mem E gtilde)
        ((((dyadicTautChar E gtilde)⁻¹ : E.Heckeˣ) : E.Hecke) • Drib.y v'))
    (fun v hvT Q _ _ τ hτ ↦ by
      have hodd := odd_orderOf_of_wild_inertia hvT Q τ hτ
      have hmul_H : ∀ a b : L ≃ₐ[H] L,
          κ ((a * b).restrictScalars F) = κ (a.restrictScalars F) + κ (b.restrictScalars F) := by
        intro a b; change κ (a.restrictScalars F * b.restrictScalars F) = _
        rw [hκ_mul, show AlgEquiv.restrictNormalHom H (a.restrictScalars F) = 1 from
          AlgEquiv.ext fun z ↦ (algebraMap H L).injective
            ((AlgEquiv.restrictNormal_commutes (a.restrictScalars F) H z).trans (a.commutes z)),
          ← MonoidAlgebra.one_def, one_smul]
      have hnpow : ∀ n : ℕ, κ ((τ ^ n).restrictScalars F) = n • κ (τ.restrictScalars F) := by
        intro n; induction n with
        | zero =>
          have h11 := hmul_H 1 1; rw [mul_one] at h11
          rw [pow_zero, zero_smul]
          exact add_left_cancel (a := κ ((1 : L ≃ₐ[H] L).restrictScalars F))
            (h11.symm.trans (add_zero _).symm)
        | succ n ih => rw [pow_succ, hmul_H, ih, succ_nsmul]
      have hord_kill : orderOf τ • κ (τ.restrictScalars F) = 0 := by
        rw [← hnpow, pow_orderOf_eq_one, ← pow_zero τ, hnpow 0, zero_smul]
      obtain ⟨m, hm⟩ := exists_two_pow_mem_dyadicEisensteinIdeal E
      have h2_kill : (2 ^ m) • κ (τ.restrictScalars F) = 0 := by
        dsimp [κ]
        rw [← map_nsmul]
        convert map_zero e
        rw [← Nat.cast_smul_eq_nsmul E.Hecke, Nat.cast_pow, Nat.cast_ofNat]
        obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _
          (kappaBarVal E Drib ((τ.restrictScalars F).liftNormal New.Ω))
        rw [← hn]; change Submodule.Quotient.mk (((2 : E.Hecke) ^ m) • n) = 0
        exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hm Submodule.mem_top)
      have hcop : Nat.Coprime (orderOf τ) (2 ^ m) :=
        Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd).symm
      have ha_dvd : addOrderOf (κ (τ.restrictScalars F)) ∣ Nat.gcd (orderOf τ) (2 ^ m) :=
        Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hord_kill)
          (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2_kill)
      rw [hcop.gcd_eq_one, Nat.dvd_one] at ha_dvd
      have h0 := addOrderOf_nsmul_eq_zero (κ (τ.restrictScalars F))
      rwa [ha_dvd, one_smul] at h0)
    (fun v hvS hvT Q _ _ τ hτ ↦ by
      let Q_fp : HeightOneSpectrum (𝓞 L) :=
        ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
      let A := New.placeOver Q_fp
      have hAQ : New.IsPlaceOver A Q_fp := New.FinPlace.isPlaceOver_placeOver Q_fp
      have hAv : New.IsPlaceOver A v := fun y ↦ by
        have h := hAQ (algebraMap (𝓞 F) (𝓞 L) y)
        rw [show algebraMap L New.Ω ↑(algebraMap (𝓞 F) (𝓞 L) y) = algebraMap F New.Ω y from
          (IsScalarTower.algebraMap_apply F L New.Ω y).symm] at h
        exact h.trans (by
          change algebraMap (𝓞 F) (𝓞 L) y ∈ Q ↔ y ∈ v.asIdeal
          rw [Ideal.LiesOver.over (P := Q) (p := v.asIdeal)]; rfl)
      have hiner : New.inertiaGroup Gal(New.Ω/F) A ≤ U := fun g hg ↦ by
        have hρ1 := G.unramified v hvS hvT A hAv g hg
        have hgH : AlgEquiv.restrictNormalHom H g = 1 := by
          obtain ⟨w, hw, hwv⟩ := hAv.exists_above (L := H)
          have hlo : w.asIdeal.LiesOver v.asIdeal := ⟨by rw [← hwv]; rfl⟩
          have hunr : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal :=
            Algebra.isUnramifiedIn_iff_forall_of_isDedekindDomain.mp
              (D.hS_ram v hvS) w.asIdeal w.isMaximal hlo
          rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := F) (L := H)] at hunr
          have hmem : AlgEquiv.restrictNormalHom H g ∈ w.asIdeal.inertia (H ≃ₐ[F] H) := by
            rw [Ideal.mem_inertia]; intro a; rw [← hw]
            have hcom : algebraMap H New.Ω ((AlgEquiv.restrictNormalHom H g • a - a : 𝓞 H) : H) =
                g • algebraMap H New.Ω (a : H) - (algebraMap H New.Ω (a : H)) ^ 1 := by
              simp only [map_sub, pow_one]
              exact congrArg (· - algebraMap H New.Ω (a : H))
                ((congrArg (algebraMap H New.Ω)
                  (integralClosure.coe_smul (AlgEquiv.restrictNormalHom H g) a)).trans
                  (AlgEquiv.restrictNormal_commutes g H (a : H)))
            rw [hcom]
            exact hg.valuation_sub_pow_lt_one ((A.valuation_le_one_iff _).mpr
              (New.Cohomology.algebraMap_ringOfIntegers_mem A a))
          rwa [hunr, Subgroup.mem_bot] at hmem
        refine ⟨hgH, ?_⟩
        have hψ1 := dyadicTautChar_eq_one_of_restrict E hgH
        have hgen0 : ribetDeltaGen G.ρ (dyadicTautChar E) g = 0 := by
          simp [ribetDeltaGen, hρ1, hψ1]
        change (Submodule.Quotient.mk (ribetCocycle G.ρ (dyadicTautChar E) Drib.lam g) : NBar E Drib) = 0
        rw [ribetCocycle, show (⟨ribetDeltaGen G.ρ (dyadicTautChar E) g,
            Submodule.subset_span ⟨g, rfl⟩⟩ : ribetDelta G.ρ (dyadicTautChar E)) = 0 from
          Subtype.ext hgen0, map_zero, smul_zero, Submodule.Quotient.mk_zero]
      have hram1 : Q_fp.asIdeal.ramificationIdx (𝓞 F) = 1 :=
        (hAv.ramification_in_tower U hAQ).2.1 hiner
      have hunr_Q : Algebra.IsUnramifiedAt (𝓞 F) Q := Ideal.ramificationIdx_eq_one_iff.mp hram1
      rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := F) (L := L)] at hunr_Q
      have hmem_Q : τ.restrictScalars F ∈ Q.inertia (L ≃ₐ[F] L) := by
        rw [Ideal.mem_inertia]; intro y
        exact hτ y
      rw [hunr_Q, Subgroup.mem_bot] at hmem_Q
      rw [hmem_Q, ← map_one (AlgEquiv.restrictNormalHom (K₁ := New.Ω) L), hκ_res,
        kappaBarVal_one, map_zero])
  let R := dyadicHiRingOver F H E.O₀ D.τ
  let f : R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] RW.Nabla →ₗ[R] M :=
    LinearMap.liftBaseChange R φ
  refine ⟨f, ?_⟩
  rw [← LinearMap.range_eq_top, eq_top_iff]
  suffices hspan : ∀ z ∈ Submodule.span E.Hecke
      (Set.range (ribetCocycle G.ρ (dyadicTautChar E) Drib.lam) ∪
        Drib.y '' {v : DyadicPlaceIdx D | v ≠ v₀}),
      e (Submodule.Quotient.mk z) ∈ LinearMap.range f by
    intro m _
    obtain ⟨q, rfl⟩ := e.surjective m
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact hspan n (Drib.span_eq_top ▸ Submodule.mem_top)
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    have hmem_phi : e (Submodule.Quotient.mk z) ∈ LinearMap.range φ := by
      rw [hφ_range]
      rcases hz with ⟨g, rfl⟩ | ⟨v, hv_ne, rfl⟩
      · refine Submodule.subset_span (Or.inl ⟨AlgEquiv.restrictNormalHom L g, ?_⟩)
        exact hκ_res g
      · refine Submodule.subset_span (Or.inr ⟨v.1, ⟨v.2, fun h ↦ hv_ne (Subtype.ext h)⟩, ?_⟩)
        simp [x, dite_eq_left_of_eq_true (eq_true v.2)]
    obtain ⟨w, hw⟩ := hmem_phi
    exact ⟨1 ⊗ₜ w, by simp [f, LinearMap.liftBaseChange_tmul, hw]⟩
  | zero => rw [Submodule.Quotient.mk_zero, map_zero]; exact (LinearMap.range f).zero_mem
  | add _ _ _ _ ih1 ih2 => rw [Submodule.Quotient.mk_add, map_add]; exact (LinearMap.range f).add_mem ih1 ih2
  | smul t z _ ih =>
    obtain ⟨r₀, hr₀⟩ := Ideal.Quotient.mk_surjective (E.φ t)
    let r : R := dyadicHiRingInvolution F H E.O₀ D.τ r₀
    have hsub_mem : t - algebraMap R E.Hecke r₀ ∈ dyadicEisensteinIdeal E := by
      change E.φ (t - algebraMap R E.Hecke r₀) = 0
      exact (E.φ.map_sub t (algebraMap R E.Hecke r₀)).trans
        (sub_eq_zero.mpr (hr₀.symm.trans (E.φ.commutes r₀).symm))
    have heq : e (Submodule.Quotient.mk (t • z)) = r • e (Submodule.Quotient.mk z) := by
      rw [he_smul, dyadicHiRingInvolution_symm_eq_self, ← Submodule.Quotient.mk_smul]
      exact congrArg e (mk_smul_eq_of_sub_mem E hsub_mem z)
    rw [heq]
    exact (LinearMap.range f).smul_mem r ih

end DescentTheorems

end Cor72CocycleDescentHelper

end Lib.BrumerStark.DyadicRibet
