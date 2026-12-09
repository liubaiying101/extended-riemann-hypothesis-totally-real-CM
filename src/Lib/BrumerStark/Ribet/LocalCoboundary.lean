module

public import Lib.BrumerStark.Ribet.CocycleDefs
import Lib.BrumerStark.Ribet.CocycleB
import Lib.BrumerStark.Ribet.LocalAtP
import Lib.ClassField.Places.ValuationSubrings
import Mathlib.Tactic.Lemma

/-!
# Local Coboundaries at `Sram` and `P'` Generators (DK Prop. 9.5 eq. (123), Thm 9.10)

Derives the local coboundary formulas at primes above `ℓ` from `b_eq_A_div_C_mul`:

* `ySram`, `local_coboundary_Sram`, and `local_coboundary_Sram_conj` (DK Prop. 9.5 eq. (123),
  `dk.txt L3860–3870`): at `v ∈ Sram`, `κ|_{G_{F,v}}` is the coboundary of `y_v = -(A_v / C_v)`
  in `B^p(ψ⁻¹)`, transported to any conjugate place `h • placeOver v`;
* `b_inertia_Pprime_mem_I` and `exists_c_Pprime` (DK Thm 9.10, `dk.txt L4140–4170`): at
  `v ∈ E.Pprime`, `b(I_v) ⊆ (A_v / C_v) I_sub` and existence of the auxiliary generator
  `c_v = (A_v / C_v) (U_v - ψ(v) + I_sub) ∈ B`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra Matrix IsMulCommutative Pointwise

namespace Lib.BrumerStark.Ribet

section LocalCoboundary

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DKSData ℓ F H} {Sram : Finset (HeightOneSpectrum (𝓞 F))}
  {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
  {G' : Subgroup (H ≃ₐ[F] H)} {χ : G' →* Oˣ} {θ : chiComponent O (H ≃ₐ[F] H) G' χ} {m : ℕ}
  {E : EisensteinCongruenceDatum ℓ F H D Sram O G' χ θ m}
  [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]
  {G : OrdinaryHilbertGaloisRepDatum E}

/-- The local lift `y_v = -(A_v / C_v)` in `B^p(ψ⁻¹)` for `v ∈ Sram`
(DK Prop. 9.5 eq. (123) and Prop. 9.7, `dk.txt L3868`, `L3968`). -/
def ySram (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ Sram) :
    BpTwist W hSram hG'_index hχ_odd :=
  ⟨(Brel W hSram).mkQ
    ⟨- W.A_over_C v (mem_asIdeal_of_mem_Sram D hSram hv),
      (B_RΨ W hSram).neg_mem (A_over_C_mem_B W hSram hv)⟩⟩

private lemma groupRingSMul_twist_val
    {hℓ_odd : ℓ ≠ 2} (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (σ : Gal(New.Ω/F)) {M : Type} [AddCommGroup M]
    [Module (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) M]
    (x : TwistMod (minusToRΨSharp hℓ_odd hG'_index χ hχ_odd θ) M) :
    (groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H σ) x).val =
      ((psiGal (O := O) (G' := G') (χ := χ) (θ := θ) σ)⁻¹).val • x.val := by
  change minusToRΨSharp hℓ_odd hG'_index χ hχ_odd θ
      (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
        (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ))) • x.val = _
  rw [minusToRΨSharp_single]
  rfl

omit [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω] in
private lemma groupRingSMul_mul {M : Type} [AddCommGroup M] [Module (ellMinusGroupRing F H ℓ) M]
    (g h : H ≃ₐ[F] H) (x : M) :
    groupRingSMul (ellMinusGroupRing F H ℓ) (g * h) x =
      groupRingSMul (ellMinusGroupRing F H ℓ) g (groupRingSMul (ellMinusGroupRing F H ℓ) h x) := by
  unfold groupRingSMul
  rw [show MonoidAlgebra.single (g * h) (1 : ℤ) =
    MonoidAlgebra.single g 1 * MonoidAlgebra.single h 1 by
      rw [MonoidAlgebra.single_mul_single, one_mul], map_mul, mul_smul]

omit [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω] in
private lemma groupRingSMul_sub {M : Type} [AddCommGroup M] [Module (ellMinusGroupRing F H ℓ) M]
    (g : H ≃ₐ[F] H) (x y : M) :
    groupRingSMul (ellMinusGroupRing F H ℓ) g (x - y) =
      groupRingSMul (ellMinusGroupRing F H ℓ) g x - groupRingSMul (ellMinusGroupRing F H ℓ) g y :=
  smul_sub _ x y

private lemma ofTsubHom_mul_mem_BrelK (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    {r : E.Tsub} (hr : r ∈ I_sub E) {y : TotalFrac G} (hy : y ∈ B W hSram) :
    TotalFrac.ofTsubHom G r * y ∈ BrelK W hSram :=
  Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨r, hr, y, hy, rfl⟩))

private lemma pow_ell_mul_mem_BrelK (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    {y : TotalFrac G} (hy : y ∈ B W hSram) :
    ((ℓ : TotalFrac G) ^ m) * y ∈ BrelK W hSram :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨y, hy, rfl⟩)

omit [NumberField.IsTotallyReal F] [NumberField.IsCMField H] in
private lemma restrictNormal_eq_of_isFrob
    (hSram : IsRamifiedPrimeSet F H Sram)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ Sram)
    {q : ℕ} {σ : Gal(New.Ω/F)} (hσ : New.IsFrob (New.placeOver v) q σ) :
    (q = 1 → AlgEquiv.restrictNormalHom H σ = 1) ∧
    (q = Ideal.absNorm v.asIdeal → AlgEquiv.restrictNormalHom H σ = galFrob F H v) := by
  have hv_unr : Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal := by simpa [hSram v] using hv
  have hA : New.IsPlaceOver (New.placeOver v) v := New.FinPlace.isPlaceOver_placeOver v
  obtain ⟨u, hu, -⟩ := hA.exists_above (L := H)
  let Q : Ideal (𝓞 H) := u.asIdeal
  have hQ_over : Q.LiesOver v.asIdeal := ⟨Ideal.ext fun x ↦ by
    rw [Ideal.mem_comap, ← hu, ← hA]
    simp only [IsScalarTower.algebraMap_apply F H New.Ω]
    rfl⟩
  have hQ_unr : Algebra.IsUnramifiedAt (𝓞 F) Q := hv_unr Q u.isPrime hQ_over
  have hArt : IsArithFrobAt (𝓞 F) (galFrob F H v) Q :=
    TauCeti.ClassFieldTheory.ideleClassArtinMap_isArithFrobAt H v Q
  set τ : H ≃ₐ[F] H := AlgEquiv.restrictNormalHom H σ
  have hτ_cong : ∀ x : 𝓞 H, τ • x - x ^ q ∈ Q := fun x ↦ by
    have hx_val : (New.placeOver v).valuation (algebraMap H New.Ω (x : H)) ≤ 1 :=
      ((New.placeOver v).valuation_le_one_iff _).mpr
        (New.Cohomology.algebraMap_ringOfIntegers_mem (New.placeOver v) x)
    have h_small := hσ.valuation_sub_pow_lt_one hx_val
    have h_eq : algebraMap H New.Ω ((τ • x - x ^ q : 𝓞 H) : H) =
        σ • algebraMap H New.Ω (x : H) - (algebraMap H New.Ω (x : H)) ^ q := by
      have hsmul : ((τ • x : 𝓞 H) : H) = τ (x : H) :=
        NumberField.algebraMap_smul_eq_apply τ x
      have hcomm : σ • algebraMap H New.Ω (x : H) = algebraMap H New.Ω (τ (x : H)) :=
        (AlgEquiv.restrictNormal_commutes σ H (x : H)).symm
      simp [hsmul, hcomm]
    rw [← h_eq] at h_small
    exact (hu _).mp h_small
  have hcard : Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) = Ideal.absNorm v.asIdeal := by
    rw [← hQ_over.over, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  refine ⟨fun hq1 ↦ ?_, fun hqN ↦ ?_⟩
  · subst hq1
    have h_mul : IsArithFrobAt (𝓞 F) (galFrob F H v * τ) Q := fun x ↦ by
      have h1 : galFrob F H v • (τ • x - x) ∈ Q := hArt.le_comap (by simpa using hτ_cong x)
      simpa [mul_smul, smul_sub] using Q.add_mem h1 (hArt x)
    simpa [← mul_assoc] using congrArg ((galFrob F H v)⁻¹ * ·)
      (NumberField.isArithFrobAt_eq_of_isUnramifiedAt h_mul hArt)
  · subst hqN
    exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt
      (fun x ↦ by rw [hcard]; exact hτ_cong x) hArt

/-- **DK Proposition 9.5 eq. (123)** (`dk.txt L3860–3870`): at `v ∈ Sram`, for every
`g ∈ decompGroup (placeOver v)`, `ι(κ(g)) = (ψ(g)⁻¹ - 1) • y_v` in `B^p(ψ⁻¹)`. -/
theorem local_coboundary_Sram [IsDomain O] [IsDiscreteValuationRing O] [Module.Finite ℤ_[ℓ] O]
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ Sram)
    {g : Gal(New.Ω/F)} (hg : g ∈ New.decompGroup Gal(New.Ω/F) (New.placeOver v)) :
    groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H g)
        (ySram W hSram hG'_index hχ_odd v hv) -
      ySram W hSram hG'_index hχ_odd v hv =
      ιTwist W hSram hG'_index hχ_odd (kappa W hSram hG'_index hχ_odd g) := by
  have hvℓ := mem_asIdeal_of_mem_Sram D hSram hv
  have hb := b_eq_A_div_C_mul W v hvℓ ⟨g, hg⟩
  obtain ⟨t, ht_eq, ht_sub⟩ := etaLoc_sub_one_mem_I_Sram hG'_coprime hG'_index W hSram hv ⟨g, hg⟩
  obtain ⟨aT, _, haT_eq, _, haT_sub, _⟩ :=
    diag_mem_Tsub_and_congr_I hG'_coprime hG'_index hχ_odd hΘ_not_unit W g
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (epsPow_sub_one_mem_span_pow E g)
  set RΨ := trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ
  set ψ : TotalFrac G := algebraMap RΨ (TotalFrac G) (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) g).val
  set ψi : TotalFrac G := algebraMap RΨ (TotalFrac G) ((psiGal (O := O) (G' := G') (χ := χ) (θ := θ) g)⁻¹).val
  set ε : TotalFrac G := TotalFrac.ofPadicIntHom G (epsPow E g).val
  set η : TotalFrac G := etaLoc W v hvℓ ⟨g, hg⟩
  set A : TotalFrac G := W.A_over_C v hvℓ
  set b : TotalFrac G := W.b g
  set a : TotalFrac G := W.a g
  set I₁ : TotalFrac G := TotalFrac.ofTsubHom G (t - 1)
  set I₂ : TotalFrac G := TotalFrac.ofTsubHom G (aT - padicIntToTsub E (epsPow E g).val)
  set C : TotalFrac G := TotalFrac.ofPadicIntHom G c
  have hψiψ : ψi * ψ = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have hη : η = 1 + I₁ := by
    dsimp only [I₁]; rw [RingHom.map_sub, RingHom.map_one, ht_eq]; ring
  have ha : a = ε + I₂ := by
    dsimp only [I₂]; rw [RingHom.map_sub, haT_eq, ofTsubHom_padicIntToTsub]; ring
  have hε : ε = 1 + (ℓ : TotalFrac G) ^ m * C := by
    have hε0 : (epsPow E g : ℤ_[ℓ]) = 1 + (ℓ : ℤ_[ℓ]) ^ m * c := by linear_combination hc
    simpa [ε, C] using congrArg (TotalFrac.ofPadicIntHom G) hε0
  have hrel : (1 - ψi) * A - ψi * b =
      I₁ * (ψi * b) + I₁ * (ψi * ε * A) + I₂ * (ψi * η * A) +
        (ℓ : TotalFrac G) ^ m * ((ψi - 1) * C * A) := by
    linear_combination -ψi * hb + (ψi * b + ψi * A * a - I₂ * ψi * A) * hη +
      (ψi * A * (1 + I₁)) * ha + ((ψi - 1) * A) * hε - (A * ε) * hψiψ
  have hA_B : A ∈ B W hSram := A_over_C_mem_B W hSram hv
  have hb_B : b ∈ B W hSram := b_mem_B W hSram g
  have hεA : ε * A ∈ B W hSram := by
    dsimp only [ε]; rw [← ofTsubHom_padicIntToTsub]; exact (B W hSram).smul_mem _ hA_B
  have hηA : η * A ∈ B W hSram := by rw [← ht_eq]; exact (B W hSram).smul_mem _ hA_B
  have hCA : C * A ∈ B W hSram := by
    dsimp only [C]; rw [← ofTsubHom_padicIntToTsub]; exact (B W hSram).smul_mem _ hA_B
  have h1 : I₁ * (ψi * b) ∈ BrelK W hSram :=
    ofTsubHom_mul_mem_BrelK W hSram ht_sub ((B_RΨ W hSram).smul_mem _ hb_B)
  have h2 : I₁ * (ψi * ε * A) ∈ BrelK W hSram := by
    rw [mul_assoc ψi ε A]
    exact ofTsubHom_mul_mem_BrelK W hSram ht_sub ((B_RΨ W hSram).smul_mem _ hεA)
  have h3 : I₂ * (ψi * η * A) ∈ BrelK W hSram := by
    rw [mul_assoc ψi η A]
    exact ofTsubHom_mul_mem_BrelK W hSram haT_sub ((B_RΨ W hSram).smul_mem _ hηA)
  have hψCA : (ψi - 1) * (C * A) ∈ B W hSram := by
    rw [show ψi - 1 = algebraMap RΨ (TotalFrac G)
      (((psiGal (O := O) (G' := G') (χ := χ) (θ := θ) g)⁻¹).val - 1) by
        rw [RingHom.map_sub, RingHom.map_one]]
    exact (B_RΨ W hSram).smul_mem _ hCA
  have h4 : (ℓ : TotalFrac G) ^ m * ((ψi - 1) * C * A) ∈ BrelK W hSram := by
    rw [mul_assoc (ψi - 1) C A]; exact pow_ell_mul_mem_BrelK W hSram hψCA
  have hmem : (1 - ψi) * A - ψi * b ∈ BrelK W hSram := by
    rw [hrel]
    exact (BrelK W hSram).add_mem ((BrelK W hSram).add_mem ((BrelK W hSram).add_mem h1 h2) h3) h4
  ext1
  rw [TwistMod.val_sub, groupRingSMul_twist_val, ιTwist, TwistMod.map_val]
  change ((psiGal (O := O) (G' := G') (χ := χ) (θ := θ) g)⁻¹).val •
        (Brel W hSram).mkQ ⟨-A, (B_RΨ W hSram).neg_mem hA_B⟩ -
      (Brel W hSram).mkQ ⟨-A, (B_RΨ W hSram).neg_mem hA_B⟩ =
    (Brel W hSram).mkQ ⟨((psiGal (O := O) (G' := G') (χ := χ) (θ := θ) g)⁻¹).val • b,
      (B_RΨ W hSram).smul_mem _ hb_B⟩
  rw [← map_smul, ← map_sub, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  change ψi * (-A) - -A - ψi * b ∈ BrelK W hSram
  rwa [show ψi * (-A) - -A - ψi * b = (1 - ψi) * A - ψi * b by ring]

/-- Transport of `local_coboundary_Sram` to any conjugate place `h • placeOver v` over `v ∈ Sram`:
the lift `y' = (h|_H) • y_v - ι(κ(h))` has projection `(h|_H) • π(y_v)` in `B¹(ψ⁻¹)` and
coboundary `ι(κ(g))` for all `g ∈ decompGroup (h • placeOver v)`. -/
theorem local_coboundary_Sram_conj [IsDomain O] [IsDiscreteValuationRing O] [Module.Finite ℤ_[ℓ] O]
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ Sram) (h : Gal(New.Ω/F)) :
    let y' : BpTwist W hSram hG'_index hχ_odd :=
      groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H h)
          (ySram W hSram hG'_index hχ_odd v hv) -
        ιTwist W hSram hG'_index hχ_odd (kappa W hSram hG'_index hχ_odd h)
    πTwist W hSram hG'_index hχ_odd y' =
      groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H h)
        (πTwist W hSram hG'_index hχ_odd (ySram W hSram hG'_index hχ_odd v hv)) ∧
    ∀ g ∈ New.decompGroup Gal(New.Ω/F) (h • New.placeOver v),
      groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H g) y' - y' =
        ιTwist W hSram hG'_index hχ_odd (kappa W hSram hG'_index hχ_odd g) := by
  intro y'
  refine ⟨?_, fun g hg ↦ ?_⟩
  · have hπ_zero : πTwist W hSram hG'_index hχ_odd
        (ιTwist W hSram hG'_index hχ_odd (kappa W hSram hG'_index hχ_odd h)) = 0 :=
      (exact_ιTwist_πTwist W hSram hG'_index hχ_odd _).mpr ⟨_, rfl⟩
    dsimp only [y']
    rw [map_sub, hπ_zero, sub_zero]
    exact map_smul (πTwist W hSram hG'_index hχ_odd) _ _
  · let r : Gal(New.Ω/F) →* (H ≃ₐ[F] H) := AlgEquiv.restrictNormalHom H
    let g₀ : Gal(New.Ω/F) := h⁻¹ * g * h
    have hg₀ : g₀ ∈ New.decompGroup Gal(New.Ω/F) (New.placeOver v) := by
      simpa [g₀] using New.conj_mem_decompGroup_smul hg (g := h⁻¹)
    have hloc := local_coboundary_Sram hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram hv hg₀
    have hcomm : r g * r h = r h * r g₀ := by
      rw [← map_mul, ← map_mul]; congr 1; dsimp only [g₀]; group
    have hcoc1 := kappa_mul hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram g h
    have hcoc2 := kappa_mul hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram h g₀
    rw [show g * h = h * g₀ by dsimp only [g₀]; group] at hcoc1
    have hι_coc := congrArg (ιTwist W hSram hG'_index hχ_odd) (hcoc1.symm.trans hcoc2)
    have hι_smul (a : H ≃ₐ[F] H) (x : B0Twist W hSram hG'_index hχ_odd) :
        ιTwist W hSram hG'_index hχ_odd (groupRingSMul (ellMinusGroupRing F H ℓ) a x) =
          groupRingSMul (ellMinusGroupRing F H ℓ) a (ιTwist W hSram hG'_index hχ_odd x) :=
      map_smul (ιTwist W hSram hG'_index hχ_odd) _ x
    simp only [map_add, hι_smul] at hι_coc
    have hlhs : groupRingSMul (ellMinusGroupRing F H ℓ) (r g) y' - y' =
        groupRingSMul (ellMinusGroupRing F H ℓ) (r h)
          (groupRingSMul (ellMinusGroupRing F H ℓ) (r g₀)
            (ySram W hSram hG'_index hχ_odd v hv) - ySram W hSram hG'_index hχ_odd v hv) -
          (groupRingSMul (ellMinusGroupRing F H ℓ) (r g)
            (ιTwist W hSram hG'_index hχ_odd (kappa W hSram hG'_index hχ_odd h)) -
            ιTwist W hSram hG'_index hχ_odd (kappa W hSram hG'_index hχ_odd h)) := by
      dsimp only [y']
      rw [groupRingSMul_sub, groupRingSMul_sub, ← groupRingSMul_mul, hcomm, groupRingSMul_mul]
      abel
    dsimp only [r] at hlhs
    rw [hlhs, hloc]
    exact sub_eq_iff_eq_add.mpr (by rw [← add_sub_assoc, eq_sub_iff_add_eq', hι_coc])

/-- **DK Thm 9.10 inertia bound** (`dk.txt L4166–4170`): for `v ∈ E.Pprime` and
`σ ∈ inertiaGroup (placeOver v)`, `b(σ) ∈ (A_v / C_v) · I_sub`. -/
theorem b_inertia_Pprime_mem_I [IsDomain O] [IsDiscreteValuationRing O] [Module.Finite ℤ_[ℓ] O]
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ E.Pprime)
    {σ : Gal(New.Ω/F)} (hσ : σ ∈ New.inertiaGroup Gal(New.Ω/F) (New.placeOver v)) :
    ∃ z : E.Tsub, z ∈ I_sub E ∧
      W.b σ = W.A_over_C v ((E.mem_Pprime v).mp hv).1 * TotalFrac.ofTsubHom G z := by
  obtain ⟨hvℓ, hvSram⟩ := (E.mem_Pprime v).mp hv
  have hσ_rest : AlgEquiv.restrictNormalHom H σ = 1 :=
    (restrictNormal_eq_of_isFrob hSram hvSram hσ).1 rfl
  have hψ : psiGal (O := O) (G' := G') (χ := χ) (θ := θ) σ = 1 := by
    dsimp only [psiGal, MonoidHom.comp_apply]
    rw [hσ_rest, map_one]
  have hb := b_eq_A_div_C_mul W v hvℓ ⟨σ, hσ.mem_decompGroup⟩
  have hη := (etaLoc_spec W v hvℓ).2.2.1 ⟨σ, hσ.mem_decompGroup⟩ hσ
  obtain ⟨aT, _, haT_eq, _, haT_sub, _⟩ :=
    diag_mem_Tsub_and_congr_I hG'_coprime hG'_index hχ_odd hΘ_not_unit W σ
  refine ⟨-(aT - padicIntToTsub E (epsPow E σ).val), (I_sub E).neg_mem haT_sub, ?_⟩
  rw [hη, mul_one, hψ, Units.val_one, map_one, one_mul] at hb
  rw [hb, RingHom.map_neg, RingHom.map_sub, haT_eq, ofTsubHom_padicIntToTsub]
  ring

/-- **DK Thm 9.10 auxiliary generator `c_v`** (`dk.txt L4140–4147`): for `v ∈ E.Pprime`,
taking `c_v = ψ(v) ε_cyc^{k-1}(σ_v) b(σ_v⁻¹)` for an arithmetic Frobenius `σ_v` at `placeOver v`
yields `c_v ∈ B` with `c_v = (A_v / C_v) ((U_v - ψ(v)) + z)` for some `z ∈ I_sub`. -/
theorem exists_c_Pprime [IsDomain O] [IsDiscreteValuationRing O] [Module.Finite ℤ_[ℓ] O]
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ E.Pprime) :
    ∃ c_v : TotalFrac G, c_v ∈ B W hSram ∧
      ∃ z : E.Tsub, z ∈ I_sub E ∧
        c_v = W.A_over_C v ((E.mem_Pprime v).mp hv).1 *
          (algebraMap E.Ttilde (TotalFrac G)
              (E.U v - algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) E.Ttilde
                (diamondChar F H (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) v)) +
            TotalFrac.ofTsubHom G z) := by
  obtain ⟨hvℓ, hvSram⟩ := (E.mem_Pprime v).mp hv
  obtain ⟨σ, hσ_dec, hσ_frob⟩ := exists_frob_at_p v
  have hσ_rest := (restrictNormal_eq_of_isFrob hSram hvSram hσ_frob).2 rfl
  set RΨ := trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ
  have hψ_eq : (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) σ).val = diamondChar F H RΨ v := by
    change algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) RΨ
        (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ)) = _
    rw [hσ_rest]; rfl
  obtain ⟨hη_unit, hη_mul, _, hη_frob⟩ := etaLoc_spec W v hvℓ
  have hη1 : etaLoc W v hvℓ 1 = 1 :=
    (hη_unit 1).mul_left_cancel (by rw [← hη_mul, one_mul, mul_one])
  have hη_inv : etaLoc W v hvℓ ⟨σ, hσ_dec⟩ * etaLoc W v hvℓ ⟨σ⁻¹, inv_mem hσ_dec⟩ = 1 := by
    have h1 : (⟨σ, hσ_dec⟩ : New.decompGroup Gal(New.Ω/F) (New.placeOver v)) *
        ⟨σ⁻¹, inv_mem hσ_dec⟩ = 1 := Subtype.ext (mul_inv_cancel σ)
    rw [← hη_mul, h1, hη1]
  have hη_U := hη_frob ⟨σ, hσ_dec⟩ hσ_frob
  have hb_inv := b_eq_A_div_C_mul W v hvℓ ⟨σ⁻¹, inv_mem hσ_dec⟩
  have hb_eq : W.b σ⁻¹ = W.A_over_C v hvℓ *
      (algebraMap RΨ (TotalFrac G) (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) σ⁻¹).val *
          TotalFrac.ofPadicIntHom G (epsPow E σ⁻¹).val *
          algebraMap E.Ttilde (TotalFrac G) (E.U v) -
        W.a σ⁻¹) := by
    have hmul := congrArg (· * etaLoc W v hvℓ ⟨σ, hσ_dec⟩) hb_inv
    dsimp only at hmul
    linear_combination hmul - (W.b σ⁻¹ + W.A_over_C v hvℓ * W.a σ⁻¹) * hη_inv +
      (W.A_over_C v hvℓ * algebraMap RΨ (TotalFrac G)
          (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) σ⁻¹).val *
          TotalFrac.ofPadicIntHom G (epsPow E σ⁻¹).val) * hη_U
  let s : TotalFrac G :=
    algebraMap RΨ (TotalFrac G) (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) σ).val *
      TotalFrac.ofPadicIntHom G (epsPow E σ).val
  let sT : E.Tsub :=
    algebraMap RΨ E.Tsub (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) σ).val *
      padicIntToTsub E (epsPow E σ).val
  have hs_eq : TotalFrac.ofTsubHom G sT = s := by
    dsimp only [sT, s]
    rw [RingHom.map_mul, ofTsubHom_padicIntToTsub]
    rfl
  refine ⟨s * W.b σ⁻¹, hs_eq ▸ (B W hSram).smul_mem sT (b_mem_B W hSram σ⁻¹), ?_⟩
  obtain ⟨aT, _, haT_eq, _, haT_sub, _⟩ :=
    diag_mem_Tsub_and_congr_I hG'_coprime hG'_index hχ_odd hΘ_not_unit W σ⁻¹
  refine ⟨-sT * (aT - padicIntToTsub E (epsPow E σ⁻¹).val),
    (I_sub E).mul_mem_left _ haT_sub, ?_⟩
  have hψ_prod :
      algebraMap RΨ (TotalFrac G) (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) σ).val *
        algebraMap RΨ (TotalFrac G) (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) σ⁻¹).val = 1 := by
    rw [← map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, map_one]
  have hε_prod :
      TotalFrac.ofPadicIntHom G (epsPow E σ).val * TotalFrac.ofPadicIntHom G (epsPow E σ⁻¹).val = 1 := by
    rw [← map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, map_one]
  have hz_eq : TotalFrac.ofTsubHom G (-sT * (aT - padicIntToTsub E (epsPow E σ⁻¹).val)) =
      algebraMap RΨ (TotalFrac G) (diamondChar F H RΨ v) - s * W.a σ⁻¹ := by
    rw [RingHom.map_mul, RingHom.map_neg, hs_eq, RingHom.map_sub, haT_eq,
      ofTsubHom_padicIntToTsub, ← hψ_eq]
    dsimp only [s]
    linear_combination algebraMap RΨ (TotalFrac G)
        (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) σ).val * hε_prod
  rw [hb_eq, hz_eq, map_sub, IsScalarTower.algebraMap_apply RΨ E.Ttilde (TotalFrac G)]
  dsimp only [s]
  linear_combination
    W.A_over_C v hvℓ * algebraMap E.Ttilde (TotalFrac G) (E.U v) *
      (TotalFrac.ofPadicIntHom G (epsPow E σ).val * TotalFrac.ofPadicIntHom G (epsPow E σ⁻¹).val *
        hψ_prod + hε_prod)

end LocalCoboundary

end Lib.BrumerStark.Ribet
