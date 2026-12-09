module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
public import Lib.HilbertGalois.BaseChange.UnramifiedDetKill
public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeShimura
public import Lib.HilbertGalois.Interface.Rank1ColmezFontaine
public import Lib.HilbertGalois.Interface.WildOrdinarity
import Lib.HilbertGalois.BaseChange.CrystallineLimitAtPlace
import Lib.HilbertGalois.BaseChange.UnramifiedOrdinarityModel
import Lib.HilbertGalois.Carayol.EvenDegreeLimit
import Lib.HilbertGalois.Local.CrystallineChar
import Lib.HilbertGalois.Local.HodgeJumpsBridge
import Lib.HilbertGalois.Local.Rank1ColmezFontaine
import Lib.HilbertGalois.Rational.GlueDvrHelpers
import Lib.PadicHodge.Characters
import Lib.PadicHodge.Crystalline.HodgeTateForms
import Lib.PadicHodge.Crystalline.HodgeTateJumps
import Lib.PadicHodge.Crystalline.Regularity
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit

/-!
# Unique unramified slope-0 line in the unramified-central-character case

Connects `CrystallineLimitAtPlace`, `UnramifiedDetKill`, and `rank1Slope0ColmezFontaine`:
1. `descend_crystalline_jumps_kill_to_K'`: descends `IsGoodAt`, `HasJumpsAt`, and `PolyKillsAt`
   from `PadicAlgCl ℓ` to `K' = FractionRing O'`.
2. `exists_unique_unramified_line_of_unramified_quat`: invokes `rank1Slope0ColmezFontaine` to
   produce the UNIQUE 1D `decompGroup`-stable unramified `K'`-eigenline of `dualDecompRepK ρ A`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial
  Lib.HilbertGalois Lib.BrumerStark Lib.HilbertGalois.Rational
open scoped Quaternion Matrix nonZeroDivisors NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section UnramifiedOrdinarity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Descends `IsGoodAt`, `HasJumpsAt {0, k-1}`, and `PolyKillsAt` from `PadicAlgCl ℓ` to
`dualDecompRepK ρ A` over `K' = FractionRing O'`. -/
theorem descend_crystalline_jumps_kill_to_K' {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {k : ℕ} (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    [Algebra ℚ_[ℓ] (FractionRing O')] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] (FractionRing O')]
    [Module.Finite ℚ_[ℓ] (FractionRing O')]
    {v : New.FinPlace F} (hv : (ℓ : 𝓞 F) ∈ v.asIdeal)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A v)
    [New.GaloisRep.PadicPlaceEmbedding F A ℓ]
    {fL : ℕ} (hfL : v.q = ℓ ^ fL)
    (ιK : FractionRing O' →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'}
    (R_geom : New.GalRep ℓ F (Fin 2))
    (hR_eq : ∀ g : New.decompGroup Gal(New.Ω/F) A,
      R_geom g.val = Matrix.GeneralLinearGroup.map ιK.toRingHom (dualDecompRepK ρ A g))
    (hgood : New.GaloisRep.IsGoodAt R_geom A)
    (hjumps : New.GaloisRep.HasJumpsAt R_geom A (fun _ ↦ ({0, (k : ℤ) - 1} : Multiset ℤ)))
    {s₀ : New.decompGroup Gal(New.Ω/F) A} (hs₀ : New.IsFrob A v.q s₀.val⁻¹)
    {α β : FractionRing O'}
    (hkill : New.GaloisRep.PolyKillsAt R_geom A s₀.val ((X - C (ιK α)) * (X - C (ιK β)))) :
    New.Period.IsCrystalline (New.Period.matrixRep (dualDecompRepK ρ A)) ∧
    (∀ u : ℤ, New.Period.jump (New.Period.overZp (New.Period.matrixRep (dualDecompRepK ρ A)))
      (Algebra.ofId ℤ_[ℓ] ℂ_[ℓ]) u ≠ 0 → 0 ≤ u) ∧
    New.Period.HasJumps (New.Period.matrixRep (dualDecompRepK ρ A))
      ((IsScalarTower.toAlgHom ℤ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ]).comp (ιK.restrictScalars ℤ_[ℓ]))
      {0, (k : ℤ) - 1} ∧
    New.Period.IsKilledBy (New.Period.matrixRep (dualDecompRepK ρ A)) s₀ fL
      ((X - C α) * (X - C β)) := by
  let _ := ‹NumberField.IsTotallyReal F›; let _ := hv; let _ := hA
  let K' := FractionRing O'; let D := New.decompGroup Gal(New.Ω/F) A
  let r : D →* GL (Fin 2) K' := dualDecompRepK ρ A
  let ρK := New.Period.matrixRep r; let R_rep := New.GaloisRep.decompRep R_geom A
  let f : (Fin 2 → K') →ₗ[ℤ_[ℓ]] (Fin 2 → PadicAlgCl ℓ) :=
    (ιK.restrictScalars ℤ_[ℓ]).toLinearMap.compLeft (Fin 2)
  have hf_equiv : ∀ g : D, ∀ x : Fin 2 → K', f (ρK g x) = R_rep g (f x) := fun g x ↦ by
    ext i
    have hrg : (R_geom g.val : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = (r g).val.map ιK.toRingHom := by
      rw [hR_eq g]; rfl
    change ιK (((r g).val *ᵥ x) i) = ((R_geom g.val).val *ᵥ (fun j ↦ ιK (x j))) i
    rw [hrg]; simp [Matrix.mulVec, dotProduct, map_mul]
  have hf_inj : ∀ x : Fin 2 → K', (∀ _ : Unit, f x = 0) → x = 0 := fun x hx ↦ by
    ext i; exact ιK.injective (by simpa [f] using congrFun (hx ()) i)
  have hcrys : New.Period.IsCrystalline ρK :=
    New.Period.IsAdmissible.of_jointly_injective (F := ⊤) (κ := Unit) le_top
      (fun _ ↦ hgood.2) (fun _ ↦ f) (fun _ ↦ Filter.Eventually.of_forall hf_equiv) hf_inj
  have hs₀_weil : New.Period.IsWeilPair (New.Period.toGp s₀) fL := by
    rw [New.Period.IsWeilPair, ← hfL, ← map_inv]
    exact New.GaloisRep.PadicPlaceEmbedding.isFrob_iff.mpr hs₀
  have h_kill : New.Period.IsKilledBy ρK s₀ fL ((X - C α) * (X - C β)) :=
    New.Period.IsKilledBy.of_jointly_injective (F := ⊤) (κ := Unit) hs₀_weil
      (fun _ ↦ f) (fun _ ↦ Filter.Eventually.of_forall hf_equiv) hf_inj le_top
      (fun _ ↦ hkill.2 (hs := s₀.property) hs₀_weil)
      (φ := ιK.toRingHom) (by simp) (fun _ a x ↦ by ext i; simp [f, map_mul])
  have h_jumps : ∀ γ : K' →ₐ[ℤ_[ℓ]] ℂ_[ℓ], New.Period.HasJumps ρK γ {0, (k : ℤ) - 1} := fun γ ↦ by
    have _ : Algebra.IsAlgebraic ℤ_[ℓ] K' :=
      IsFractionRing.comap_isAlgebraic_iff.mpr (Algebra.IsAlgebraic.of_finite ℚ_[ℓ] K')
    obtain ⟨δ, hδ⟩ := New.Period.exists_algHom_lift γ
    let δQ : K' →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ :=
      δ.extendScalarsOfIsLocalization ℚ_[ℓ] (nonZeroDivisors ℤ_[ℓ])
    let eK : K' ≃ₐ[ℚ_[ℓ]] ιK.fieldRange := AlgEquiv.ofInjectiveField ιK
    let σHom : PadicAlgCl ℓ →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ :=
      (δQ.comp eK.symm.toAlgHom).liftNormal (PadicAlgCl ℓ)
    let g : New.Gp ℓ := σHom.restrictNormal' (PadicAlgCl ℓ)
    have hσ_eq (x : K') : σHom (ιK x) = δ x := by
      have h3 := AlgHom.liftNormal_commutes (δQ.comp eK.symm.toAlgHom) (PadicAlgCl ℓ) ⟨ιK x, x, rfl⟩
      change σHom (ιK x) = δQ (eK.symm ⟨ιK x, x, rfl⟩) at h3
      rw [h3]; exact congrArg δQ (eK.symm_apply_apply x)
    let γ' : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ] :=
      (IsScalarTower.toAlgHom ℤ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ]).comp (σHom.restrictScalars ℤ_[ℓ])
    have hγ'_gp (x : PadicAlgCl ℓ) : γ' x = ↑(g x) :=
      congrArg (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ])
        (AlgHom.restrictNormal_commutes σHom (PadicAlgCl ℓ) x).symm
    have hγ'_comp : γ'.comp (ιK.restrictScalars ℤ_[ℓ]) = γ :=
      AlgHom.ext fun x ↦ by
        change algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (σHom (ιK x)) = γ x
        rw [hσ_eq x]; exact (hδ x).symm
    let φ : K' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ := ιK.restrictScalars ℤ_[ℓ]
    let f_sl : (Fin 2 → K') →ₛₗ[AlgHom.toRingHom φ] (Fin 2 → PadicAlgCl ℓ) :=
      ⟨⟨f, f.map_add⟩, fun c x ↦ by ext i; simp [f, φ, map_mul]⟩
    have hb (i : Fin 2) : f_sl (Pi.basisFun K' (Fin 2) i) =
        Pi.basisFun (PadicAlgCl ℓ) (Fin 2) i := by
      ext m; change ιK (Pi.basisFun K' (Fin 2) i m) = Pi.basisFun (PadicAlgCl ℓ) (Fin 2) i m
      simp [Pi.single_apply]
    intro u
    exact ((hjumps hγ'_gp u).trans (by
      rw [← hγ'_comp]
      exact New.Period.jump_baseChange f_sl (Pi.basisFun K' (Fin 2))
        (Pi.basisFun (PadicAlgCl ℓ) (Fin 2)) hb (Filter.Eventually.of_forall hf_equiv))).symm
  have hnonneg : ∀ u : ℤ,
      New.Period.jump (New.Period.overZp ρK) (Algebra.ofId ℤ_[ℓ] ℂ_[ℓ]) u ≠ 0 → 0 ≤ u := by
    intro u hu; rw [← Local.jump_overQp_eq_jump_overZp] at hu
    exact Local.nonneg_jumps_overQp_of_twist hcrys.isPotentiallyCrystalline
      (unramModelRep_nonneg k hk3)
      (fun γ w ↦ by rw [h_jumps γ w, unramModelRep_hasJumps k γ w]) u hu
  exact ⟨hcrys, hnonneg,
    h_jumps ((IsScalarTower.toAlgHom ℤ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ]).comp (ιK.restrictScalars ℤ_[ℓ])),
    h_kill⟩

/-- **Unramified-case unique ordinary eigenline**: when `localUnitChar Q.ω v = 1`, there exists a
UNIQUE 1D `decompGroup`-stable `K'`-line `W` of `dualDecompRepK ρ A` on which `inertiaGroup` acts
trivially and every geometric Frobenius acts by `Q.α_v`. -/
theorem exists_unique_unramified_line_of_unramified_quat
    (hJL : QuaternionJLProp) (hCar : Carayol.CarayolSplitPrimeShimuraProp)
    {ℓ : ℕ} [Fact ℓ.Prime] (hdeg : 2 ≤ Module.finrank ℚ F) (heven : Even (Module.finrank ℚ F))
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} (hι : Function.Injective ι)
    {v v₀ : New.FinPlace F} (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    (hvv₀ : v ≠ v₀) (Q : QuatOrdinaryData ℓ F k O' ι v)
    (hω_unram : localUnitChar Q.ω v = 1)
    {S_bad : Finset (New.FinPlace F)} (hS_le : Q.S ⊆ S_bad)
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'} (hρ_cont : IsAdicContinuousRep ρ)
    (hρ_ss : IsSemisimpleGalRep ρ)
    (hmatch : ∀ u : New.FinPlace F, u ∉ S_bad → u.q.Prime → (ℓ : 𝓞 F) ∉ u.asIdeal →
      ∀ B : New.ClosurePlace, New.IsPlaceOver B u →
        ∀ τ : Gal(New.Ω/F), New.IsFrob B u.q τ →
          ι (Matrix.trace (ρ τ : Matrix (Fin 2) (Fin 2) O')) = Q.a_T u ∧
          ι ((ρ τ : Matrix (Fin 2) (Fin 2) O').det) = (u.q : ℂ) * Q.a_S u)
    (A : New.ClosurePlace) (hA : New.IsPlaceOver A v) :
    ∃! W : Submodule (FractionRing O') (Fin 2 → FractionRing O'),
      Module.finrank (FractionRing O') W = 1 ∧
      (∀ g : New.decompGroup Gal(New.Ω/F) A, ∀ y ∈ W,
        (dualDecompRepK ρ A g : Matrix (Fin 2) (Fin 2) (FractionRing O')) *ᵥ y ∈ W) ∧
      (∀ g : New.decompGroup Gal(New.Ω/F) A, g.val ∈ New.inertiaGroup Gal(New.Ω/F) A →
        ∀ y ∈ W, (dualDecompRepK ρ A g : Matrix (Fin 2) (Fin 2) (FractionRing O')) *ᵥ y = y) ∧
      (∀ s : New.decompGroup Gal(New.Ω/F) A, New.IsFrob A v.q s.val⁻¹ →
        ∀ y ∈ W, (dualDecompRepK ρ A s : Matrix (Fin 2) (Fin 2) (FractionRing O')) *ᵥ y =
          (algebraMap O' (FractionRing O') Q.α_v) • y) := by
  classical
  have : New.ThePrime ℓ := ⟨⟩
  obtain ⟨c_v, hc_v⟩ := Q.ω_unif_val_O'
  let K' := FractionRing O'
  have hℓ0 : (ℓ : O') ≠ 0 := fun h ↦
    (Nat.cast_ne_zero (R := ℂ)).mpr (Fact.out : ℓ.Prime).ne_zero (by simpa using congrArg ι h)
  have hinjZ : Function.Injective (algebraMap ℤ_[ℓ] O') := (injective_iff_map_eq_zero _).mpr fun z hz ↦ by
    by_contra hz0
    have hpu := congrArg (algebraMap ℤ_[ℓ] O') (PadicInt.unitCoeff_spec hz0)
    rw [hz, map_mul, map_pow, map_natCast] at hpu
    exact absurd hpu.symm (mul_ne_zero
      ((PadicInt.unitCoeff hz0).map (algebraMap ℤ_[ℓ] O').toMonoidHom).ne_zero (pow_ne_zero _ hℓ0))
  let fQ : ℚ_[ℓ] →+* K' := IsFractionRing.lift (A := ℤ_[ℓ]) (K := ℚ_[ℓ])
    (g := (algebraMap O' K').comp (algebraMap ℤ_[ℓ] O')) ((IsFractionRing.injective O' K').comp hinjZ)
  let : Algebra ℚ_[ℓ] K' := fQ.toAlgebra
  have : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] K' := IsScalarTower.of_algebraMap_eq fun z ↦
    (IsFractionRing.lift_algebraMap (A := ℤ_[ℓ]) (K := ℚ_[ℓ])
      (g := (algebraMap O' K').comp (algebraMap ℤ_[ℓ] O')) ((IsFractionRing.injective O' K').comp hinjZ) z).symm
  have h_inv_mem (b : O') (hb0 : b ≠ 0) :
      ∃ (q0 : ℤ_[ℓ]) (r' : O'), q0 ≠ 0 ∧ b * r' = algebraMap ℤ_[ℓ] O' q0 := by
    obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[ℓ]) b
    have hex : ∃ d : ℕ, ∃ q : ℤ_[ℓ][X], q ≠ 0 ∧ q.natDegree = d ∧ aeval b q = 0 :=
      ⟨p.natDegree, p, hp_monic.ne_zero, rfl, hp_eval⟩
    obtain ⟨q, hq0, hqdeg, hqeval⟩ := Nat.find_spec hex
    have hq_c0 : q.coeff 0 ≠ 0 := fun h0 ↦ by
      obtain ⟨rₚ, hr⟩ := Polynomial.X_dvd_iff.mpr h0
      have hr0 : rₚ ≠ 0 := fun h ↦ hq0 (by simp [hr, h])
      exact Nat.find_min hex (by rw [← hqdeg, hr, natDegree_X_mul hr0]; omega)
        ⟨rₚ, hr0, rfl, (mul_eq_zero.mp (by simpa [hr, map_mul, aeval_X] using hqeval)).resolve_left hb0⟩
    obtain ⟨rₚ, hr⟩ := Polynomial.X_dvd_iff.mpr (show (q - C (q.coeff 0)).coeff 0 = 0 by simp)
    exact ⟨-(q.coeff 0), aeval b rₚ, neg_ne_zero.mpr hq_c0, by simpa [hqeval, map_neg] using (congrArg (aeval b) hr).symm⟩
  have : Module.Finite ℚ_[ℓ] K' := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ_[ℓ]) (M := O')
    refine Module.finite_def.mpr ⟨s.image (algebraMap O' K'), eq_top_iff.mpr fun y _ ↦ ?_⟩
    have h_alg_mem (x : O') :
        algebraMap O' K' x ∈ Submodule.span ℚ_[ℓ] (s.image (algebraMap O' K') : Set K') := by
      refine Submodule.span_induction (fun z hz ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz)))
        (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun c _ _ hu ↦ by
          rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℤ_[ℓ] O' K',
            IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] K', ← Algebra.smul_def]
          exact Submodule.smul_mem _ _ hu) (show x ∈ Submodule.span ℤ_[ℓ] (s : Set O') by simp [hs])
    obtain ⟨a, b, hb_mem, rfl⟩ := IsFractionRing.div_surjective (A := O') y
    obtain ⟨q0, r', hq0, hbr⟩ := h_inv_mem b (nonZeroDivisors.ne_zero hb_mem)
    rw [show algebraMap O' K' a / algebraMap O' K' b =
        (algebraMap ℤ_[ℓ] ℚ_[ℓ] q0)⁻¹ • algebraMap O' K' (a * r') by
      rw [div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective O' K')).mpr (nonZeroDivisors.ne_zero hb_mem)),
        Algebra.smul_def, mul_assoc, ← map_mul, mul_assoc a r' b, mul_comm r' b, hbr, map_mul,
        ← IsScalarTower.algebraMap_apply ℤ_[ℓ] O' K', IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] K',
        mul_left_comm, ← map_mul,
        inv_mul_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ])).mpr hq0), map_one, mul_one]]
    exact Submodule.smul_mem _ _ (h_alg_mem (a * r'))
  have : Algebra.IsAlgebraic ℚ_[ℓ] K' := Algebra.IsAlgebraic.of_finite ℚ_[ℓ] K'
  let ιK : K' →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ := IsAlgClosed.lift
  let j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ :=
    (ιK.restrictScalars ℤ_[ℓ]).comp (IsScalarTower.toAlgHom ℤ_[ℓ] O' K')
  obtain ⟨e, he⟩ := New.exists_comap_intQpBar_eq (p := ℓ) (hA.valuation_natCast_lt_one_iff.mpr hv)
  obtain ⟨jGp, h_induces⟩ := New.exists_inducesPlace F Gal(New.Ω/F) he
  let : New.GaloisRep.PadicPlaceEmbedding F A ℓ :=
    { toGp := jGp, isOpen_range := ⟨h_induces.2.1.isOpen_range⟩, e := e, inducesPlace := h_induces }
  obtain ⟨fL, hfL⟩ : ∃ fL : ℕ, v.q = ℓ ^ fL := by
    obtain ⟨p, fL, -, hp_mem, hp_prime, hp_pow⟩ := v.asIdeal.exists_prime_and_absNorm_eq_pow
    have hpeq : p = ℓ := by
      by_contra hne
      have hcop : Nat.Coprime p ℓ := (Nat.Prime.coprime_iff_not_dvd hp_prime).mpr
        fun h ↦ hne ((Nat.Prime.dvd_iff_eq Fact.out hp_prime.ne_one).mp h).symm
      have hab := Nat.gcd_eq_gcd_ab p ℓ
      rw [hcop.gcd_eq_one] at hab
      exact one_ne_zero (α := New.ResField v) (by
        have hp0 : (p : New.ResField v) = 0 := by simpa using New.algebraMap_ResField_eq_zero.mpr hp_mem
        have hℓ0 : (ℓ : New.ResField v) = 0 := by simpa using New.algebraMap_ResField_eq_zero.mpr hv
        simpa [hp0, hℓ0] using congrArg (Int.cast (R := New.ResField v)) hab)
    exact ⟨fL, by simpa [New.FinPlace.q, hpeq] using hp_pow⟩
  obtain ⟨φ₀, hφ₀⟩ := hA.exists_isFrob Gal(New.Ω/F)
  let s₀ : New.decompGroup Gal(New.Ω/F) A := ⟨φ₀, hφ₀.1⟩⁻¹
  have hs₀ : New.IsFrob A v.q s₀.val⁻¹ := by simpa [s₀] using hφ₀
  obtain ⟨ιp, hgood, hjumps, hkills⟩ := crystalline_and_polyKillsAt_of_unramified_quat
    hJL hCar hdeg heven hk_odd hk3 hι j hv hv₀ hvv₀ Q hω_unram hS_le hρ_cont hρ_ss
    (fun u huS hu_pr hu_ell B hBu τ hτ ↦ (hmatch u huS hu_pr hu_ell B hBu τ hτ).1) hc_v A hA
  let _ : New.PadicIso ℓ := ιp
  let α : K' := algebraMap O' K' Q.α_v
  let β : K' := algebraMap O' K' ((c_v : O') * (v.q : O') ^ (k - 1)) / α
  let R_geom : New.GalRep ℓ F (Fin 2) :=
    dualGL2.comp ((Matrix.GeneralLinearGroup.map j.toRingHom).comp ρ)
  have hR_eq : ∀ g : New.decompGroup Gal(New.Ω/F) A,
      R_geom g.val = Matrix.GeneralLinearGroup.map ιK.toRingHom (dualDecompRepK ρ A g) := fun g ↦ by
    apply Units.ext; ext i m
    have hl : (R_geom g.val : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
        ((Matrix.GeneralLinearGroup.map j.toRingHom (ρ g.val)⁻¹ : GL (Fin 2) (PadicAlgCl ℓ)) :
          Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))ᵀ := by dsimp [R_geom, dualGL2]; rw [← map_inv]
    have hr : (Matrix.GeneralLinearGroup.map ιK.toRingHom (dualDecompRepK ρ A g) : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
        (((Matrix.GeneralLinearGroup.map (algebraMap O' K') (ρ g.val)⁻¹ : GL (Fin 2) K') : Matrix (Fin 2) (Fin 2) K')ᵀ).map ιK.toRingHom := by
      change (((((Matrix.GeneralLinearGroup.map (algebraMap O' K') (ρ g.val))⁻¹ : GL (Fin 2) K') : Matrix (Fin 2) (Fin 2) K')ᵀ).map ιK.toRingHom) = _
      rw [← map_inv]
    rw [hl, hr]; rfl
  have hkill_R : New.GaloisRep.PolyKillsAt R_geom A s₀.val ((X - C (ιK α)) * (X - C (ιK β))) := by
    have hιK_β : ιK β = j (c_v : O') * (v.q : PadicAlgCl ℓ) ^ (k - 1) / j Q.α_v := by
      simp [β, α, map_div₀, map_mul, map_pow, map_natCast]; rfl
    rw [show ιK α = j Q.α_v from rfl, hιK_β]; exact hkills s₀.val hs₀
  obtain ⟨hcrys, hnonneg, hjumpsK, hkillsK⟩ := descend_crystalline_jumps_kill_to_K'
    hk3 hv hA hfL ιK R_geom hR_eq hgood hjumps hs₀ hkill_R
  have hα_ne : α ≠ 0 := by
    simpa [α] using (map_ne_zero_iff _ (IsFractionRing.injective O' K')).mpr Q.α_v_unit.ne_zero
  have hdet_kill : New.Period.IsKilledBy (detMatrixRep (dualDecompRepK ρ A)) s₀ fL (X - C (α * β)) := by
    rw [mul_div_cancel₀ _ hα_ne]
    exact detMatrixRep_isKilledBy_of_unramified hk_odd hk3 hι hv hA hfL Q hω_unram hS_le hρ_cont
      (fun u huS hu_pr hu_ell B hBu τ hτ ↦ (hmatch u huS hu_pr hu_ell B hBu τ hτ).2) hc_v s₀ hs₀
  have hj_unit (u : O'ˣ) : ‖j (u : O')‖ = 1 := by
    have hp : ‖j (u : O')‖ * ‖j ((u⁻¹ : O'ˣ) : O')‖ = 1 := by rw [← norm_mul, ← map_mul]; simp
    nlinarith [padicAlgHom_norm_le_one j (u : O'), padicAlgHom_norm_le_one j ((u⁻¹ : O'ˣ) : O'),
      norm_nonneg (j (u : O')), norm_nonneg (j ((u⁻¹ : O'ˣ) : O'))]
  have hα_norm : ‖ιK α‖ = 1 := hj_unit Q.α_v_unit.unit
  have hβ_norm : ‖ιK β‖ = (ℓ : ℝ) ^ (-(((k - 1) * fL : ℕ) : ℤ)) := by
    have hq_norm : ‖(v.q : PadicAlgCl ℓ)‖ = (ℓ : ℝ) ^ (-(fL : ℤ)) := by
      rw [hfL, Nat.cast_pow, norm_pow, New.norm_p_eq_inv, zpow_neg, zpow_natCast, inv_pow]
    have hιK_β : ιK β = j (c_v : O') * (v.q : PadicAlgCl ℓ) ^ (k - 1) / j Q.α_v := by
      simp [β, α, map_div₀, map_mul, map_pow, map_natCast]; rfl
    rw [hιK_β, norm_div, norm_mul, norm_pow, hj_unit c_v, show j Q.α_v = ιK α from rfl,
      hα_norm, one_mul, div_one, hq_norm, ← _root_.zpow_natCast, ← _root_.zpow_mul]
    congr 1; push_cast; ring
  have hr_cont : Continuous (fun g : New.decompGroup Gal(New.Ω/F) A ↦
      (dualDecompRepK ρ A g : Matrix (Fin 2) (Fin 2) K').map ιK) := by
    have hv : Continuous (Units.val : GL (Fin 2) (PadicAlgCl ℓ) →
        Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) := Units.continuous_val
    have h_d : Continuous (dualGL2 (R := PadicAlgCl ℓ)) := Units.continuous_iff.mpr
      ⟨continuous_pi fun i ↦ continuous_pi fun m ↦ (continuous_apply i).comp ((continuous_apply m).comp (hv.comp continuous_inv)),
       continuous_pi fun i ↦ continuous_pi fun m ↦ (continuous_apply i).comp ((continuous_apply m).comp hv)⟩
    have hR_cont : Continuous R_geom := h_d.comp (continuous_of_isAdicContinuousRep j hρ_cont)
    rw [show (fun g : New.decompGroup Gal(New.Ω/F) A ↦ (dualDecompRepK ρ A g : Matrix (Fin 2) (Fin 2) K').map ιK) =
        fun g ↦ (R_geom g.val : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) from funext fun g ↦ by ext i m; rw [hR_eq g]; rfl]
    exact Units.continuous_val.comp (hR_cont.comp continuous_subtypeVal)
  obtain ⟨V₀, ⟨hV₀_rank, η, hV₀_act, hη_inert, hη_frob⟩, hV₀_uniq⟩ :=
    rank1Slope0ColmezFontaine ℓ F v hv A hA fL hfL K' ιK (dualDecompRepK ρ A)
      hr_cont hcrys hnonneg k hk3 hjumpsK α β hα_norm hβ_norm s₀ hs₀ hkillsK hdet_kill
  refine ⟨V₀, ⟨hV₀_rank,
    fun g y hy ↦ (hV₀_act g y hy).symm ▸ V₀.smul_mem _ hy,
    fun g hg y hy ↦ by rw [hV₀_act g y hy, hη_inert g hg, Units.val_one, one_smul],
    fun s hs y hy ↦ by rw [hV₀_act s y hy, hη_frob s hs]⟩,
    fun W ⟨hW_rank, hW_stab, hW_inert, hW_frob⟩ ↦ ?_⟩
  have _ := Module.nontrivial_of_finrank_pos (R := K') (hW_rank.symm ▸ zero_lt_one)
  obtain ⟨⟨w₀, hw₀_mem⟩, hne⟩ := exists_ne (0 : W)
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
  have hW_span : W = Submodule.span K' {w₀} :=
    (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀_mem))
      (by rw [finrank_span_singleton hw₀_ne, hW_rank])).symm
  have h_coeff (g : New.decompGroup Gal(New.Ω/F) A) :
      ∃ c : K'ˣ, (dualDecompRepK ρ A g : Matrix (Fin 2) (Fin 2) K') *ᵥ w₀ = (c : K') • w₀ := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hW_span ▸ hW_stab g w₀ hw₀_mem)
    have hc_ne : c ≠ 0 := fun h0 ↦ hw₀_ne <| by
      have h2 := congrArg ((dualDecompRepK ρ A g)⁻¹.val *ᵥ ·) (by rw [← hc, h0, zero_smul] :
        (dualDecompRepK ρ A g : Matrix (Fin 2) (Fin 2) K') *ᵥ w₀ = 0)
      rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h2
    exact ⟨Units.mk0 c hc_ne, hc.symm⟩
  choose c_fun hc_fun using h_coeff
  let η₁ : New.decompGroup Gal(New.Ω/F) A →* K'ˣ :=
    { toFun := c_fun
      map_one' := Units.ext <| (smul_left_injective K' hw₀_ne) <| by
        simpa [one_smul] using (hc_fun 1).symm
      map_mul' := fun g h ↦ Units.ext <| (smul_left_injective K' hw₀_ne) <| by
        have hm := hc_fun (g * h)
        rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hc_fun h, Matrix.mulVec_smul,
          hc_fun g, smul_smul] at hm
        exact hm.symm.trans (by rw [Units.val_mul, mul_comm]) }
  refine hV₀_uniq W ⟨hW_rank, η₁, fun g y hy ↦ ?_, fun g hg ↦ Units.ext <|
    (smul_left_injective K' hw₀_ne) (by
      have hi := hW_inert g hg w₀ hw₀_mem; rw [hc_fun g] at hi; exact hi.trans (one_smul K' w₀).symm),
    fun s hs ↦ (smul_left_injective K' hw₀_ne) (by
      have hf := hW_frob s hs w₀ hw₀_mem; rw [hc_fun s] at hf; exact hf)⟩
  rw [hW_span] at hy; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [Matrix.mulVec_smul, hc_fun g, smul_comm]; rfl

end UnramifiedOrdinarity

end Lib.HilbertGalois.BaseChange
