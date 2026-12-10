module

public import Lib.HilbertGalois.Carayol.CarayolEichlerShimura
public import Lib.HilbertGalois.Carayol.CarayolOddRankGlue
public import Lib.HilbertGalois.Carayol.ExistsCarayolHodgeTate
import Lib.PadicComparison.CrystallineFrobenius
import Mathlib.Algebra.Order.Star.Int

/-!
# Kuga–Sato eigenquotients, symplectic duality, and Hodge–Tate pinning for `CarayolShimuraProp`

Assembles the Carayol Kuga–Sato Galois-representation pipeline:
* `carayol_good_and_polyKillsAt_of_eigenQuotient_at_ell`: from a proper charted `Y → Spec R`
  with a degree-2 congruence cover `W → Y` at `wE ∣ u ∣ ℓ`, any `IsEigenQuotient` for `(T_u, S_u)`
  is `IsGoodAt` (crystalline) and satisfies `PolyKillsAt` for `carayolHeckePoly u.q (ιℓ (a_T u)) (ιℓ (a_S u))`.
* `carayolCurveGalRepData_of_symplectic_occursIn`: refines `CarayolMatsushimaTransfer` so that
  only `OccursIn` Hodge–Tate jumps `{0, k - 1}` are needed (pinned to exact
  `HasJumpsAt` via `carayol_hasJumpsAt_of_occursIn_fin2`).
* `carayolShimura_of_symplecticRealization`: reduces `CarayolShimuraProp` to
  `CarayolSymplecticRealizationProp`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Matrix Polynomial ModuleCat.Algebra
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

/-- **Minimal symplectic realization contract** over `E_d = F(√-d)` (`d ≡ 7 [MOD 8]` splitting `ℓ`):
a 2-dimensional continuous `CarayolSymplecticPairing` with Poincaré similitude and Eichler–Shimura
annihilation away from `ℓ`, and crystalline + `OccursIn` jumps `{0, k - 1}` + `PolyKillsAt` at `ℓ`
(exact `HasJumpsAt` and `CarayolShimuraProp` over `F` follow automatically!). -/
def CarayolSymplecticRealizationProp : Prop :=
  ∀ (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω],
    2 ≤ Module.finrank ℚ F →
    ∀ (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀),
    D.IsIndefiniteCurveQuat τ₀ →
    (D.ramFinPlaces = ∅ ∨
      ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀}) →
    ∀ (φ : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (k : ℕ), 2 ≤ k →
    ∀ (w : QuatWeight F),
    (∀ τ : InfinitePlace F, 2 ≤ w.k τ) →
    (∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ)) →
    ∀ (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic),
    IsOpen (K : Set D.QuatAdelic) →
    K ≤ D.adelicOrderUnits 𝒪 →
    ∀ (S : Finset (New.FinPlace F)),
    (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S →
      IsMaximalCompactAt D K v (φ v hv)) →
    ∀ (f_D : IndefQuatFn D τ₀ w),
    f_D ∈ IndefQuatForms D τ₀ hsplit w K →
    f_D ≠ 0 →
    ∀ (a_T a_S : New.FinPlace F → ℂ),
    (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S →
      indefQuatHeckeT D v (φ v hv) K f_D = a_T v • f_D) →
    (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S → ∀ z : UpperHalfPlane,
      quatRightTranslate (D.diagAtPlace v (φ v hv) (New.uniformizer v) (New.uniformizer v))
        (f_D z) = a_S v • f_D z) →
    ∀ (d : ℕ) [New.PrimeSevenModEight d],
    New.chiK d ℓ = 1 →
    haveI : NumberField.IsCMField (cmCompositum F d) := cmCompositum_isCMField F d
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (PadicAlgCl ℓ) V)
      (P : CarayolSymplecticPairing (PadicAlgCl ℓ) Gal(New.Ω / cmCompositum F d) V)
      (b : Module.Basis (Fin 2) (PadicAlgCl ℓ) V),
      Continuous (P.toGL2 b) ∧
      (∀ v : New.FinPlace F, D.IsSplitAtFinPlace v → v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ wE : New.FinPlace (cmCompositum F d), wE.below F = v → star wE ≠ wE → wE.q = v.q →
          ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
            (∀ g ∈ New.inertiaGroup Gal(New.Ω / cmCompositum F d) A, P.toGL2 b g = 1) ∧
            (∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A wE.q s⁻¹ →
              (P.similitude s : PadicAlgCl ℓ) = New.ιℓ ((v.q : ℂ) * a_S v) ∧
              Polynomial.aeval (P.rep s)
                (carayolHeckePoly v.q (New.ιℓ (a_T v)) (New.ιℓ (a_S v))) = 0)) ∧
      (∀ (ρss : New.GalRep ℓ (cmCompositum F d) (Fin 2)),
        (∀ g : Gal(New.Ω / cmCompositum F d),
          (ρss g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace =
            (P.toGL2 b g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace) →
        ∀ u : New.FinPlace F, (ℓ : 𝓞 F) ∈ u.asIdeal →
          New.inducedPrime (p := ℓ) τ₀.embedding = u →
          D.IsSplitAtFinPlace u → u ∉ S →
          (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u →
            w.k τ = k ∧ w.detPow τ = 0) →
          ∀ wE : New.FinPlace (cmCompositum F d), wE.below F = u → star wE ≠ wE → wE.q = u.q →
            ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
              New.GaloisRep.IsGoodAt ρss A ∧
              New.GaloisRep.JumpsRelAt ρss A New.GaloisRep.OccursIn
                (fun _ ↦ carayolJumpPair k) ∧
              ∀ s : Gal(New.Ω / cmCompositum F d), New.IsFrob A wE.q s⁻¹ →
                New.GaloisRep.PolyKillsAt ρss A s
                  (carayolHeckePoly u.q (New.ιℓ (a_T u)) (New.ιℓ (a_S u))))

section EndToEndAssembly

private lemma infinite_residueField_intQpBar (ℓ : ℕ) [New.ThePrime ℓ]
    (hℓ_lt : (New.intQpBar ℓ).valuation (ℓ : PadicAlgCl ℓ) < 1) :
    Infinite (IsLocalRing.ResidueField (New.intQpBar ℓ)) := by
  classical
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let k := IsLocalRing.ResidueField (New.intQpBar ℓ)
  have : Fintype k := Fintype.ofFinite k
  let N : ℕ := ℓ * Fintype.card k + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  let P : Polynomial (PadicAlgCl ℓ) := Polynomial.X ^ N - Polynomial.C 1
  have hP_deg : P.natDegree = N := Polynomial.natDegree_X_pow_sub_C 1
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (hP_deg ▸ hN_pos)
  have hP_sep : P.Separable :=
    Polynomial.separable_X_pow_sub_C 1 (by exact_mod_cast hN_pos.ne') one_ne_zero
  have hP_card : P.roots.toFinset.card = N := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hP_sep),
      IsAlgClosed.card_roots_eq_natDegree, hP_deg]
  have hroot_pow {z : PadicAlgCl ℓ} (hz : z ∈ P.roots.toFinset) : z ^ N = 1 := by
    have h0 := (Polynomial.mem_roots hP_ne).mp (Multiset.mem_toFinset.mp hz)
    simpa [P, sub_eq_zero] using h0
  have hroot_mem {z : PadicAlgCl ℓ} (hz : z ∈ P.roots.toFinset) : z ∈ New.intQpBar ℓ := by
    by_contra hnot
    have hlt : 1 < (New.intQpBar ℓ).valuation z :=
      lt_of_not_ge fun hle ↦ hnot ((New.intQpBar ℓ).mem_of_valuation_le_one z hle)
    have hpow : 1 < (New.intQpBar ℓ).valuation (z ^ N) := by
      rw [map_pow]
      exact one_lt_pow₀ hlt hN_pos.ne'
    rw [hroot_pow hz, map_one] at hpow
    exact lt_irrefl 1 hpow
  let res : P.roots.toFinset → k :=
    fun z ↦ IsLocalRing.residue (New.intQpBar ℓ) ⟨z.1, hroot_mem z.2⟩
  have hinj : Function.Injective res := by
    intro z₁ z₂ hres
    by_contra hne
    let x : New.intQpBar ℓ := ⟨z₁.1 * z₂.1 ^ (N - 1),
      mul_mem (hroot_mem z₁.2) (pow_mem (hroot_mem z₂.2) _)⟩
    have hx_pow : x ^ N = 1 := Subtype.ext <| by
      push_cast [x]
      rw [mul_pow, hroot_pow z₁.2, one_mul, ← pow_mul, mul_comm (N - 1) N, pow_mul,
        hroot_pow z₂.2, one_pow]
    have hx_ne : x ≠ 1 := fun h1 ↦ hne <| Subtype.ext <| by
      have h1' : z₁.1 * z₂.1 ^ (N - 1) = 1 := congrArg Subtype.val h1
      calc z₁.1 = (z₁.1 * z₂.1 ^ (N - 1)) * z₂.1 := by
            rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hN_pos, hroot_pow z₂.2, mul_one]
        _ = z₂.1 := by rw [h1', one_mul]
    have hx_res : IsLocalRing.residue (New.intQpBar ℓ) x = 1 := by
      change IsLocalRing.residue (New.intQpBar ℓ)
        (⟨z₁.1, hroot_mem z₁.2⟩ * ⟨z₂.1, hroot_mem z₂.2⟩ ^ (N - 1)) = 1
      rw [map_mul, map_pow]
      change res z₁ * res z₂ ^ (N - 1) = 1
      rw [hres, ← pow_succ', Nat.sub_add_cancel hN_pos, ← map_pow]
      have hz₂_pow : (⟨z₂.1, hroot_mem z₂.2⟩ : New.intQpBar ℓ) ^ N = 1 :=
        Subtype.ext (hroot_pow z₂.2)
      rw [hz₂_pow, map_one]
    have hsum0 : ∑ i ∈ Finset.range N, x ^ i = 0 := by
      have hmul : (∑ i ∈ Finset.range N, x ^ i) * (x - 1) = 0 := by
        rw [geom_sum_mul, hx_pow, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hx_ne)
    have hN0 : (N : k) = 0 := by
      have h0 := congrArg (IsLocalRing.residue (New.intQpBar ℓ)) hsum0
      simpa [map_sum, map_pow, hx_res] using h0
    have hℓ0 : (ℓ : k) = 0 := by
      rw [← map_natCast (IsLocalRing.residue (New.intQpBar ℓ)) ℓ,
        IsLocalRing.residue_eq_zero_iff]
      exact ((New.intQpBar ℓ).valuation_lt_one_iff (ℓ : New.intQpBar ℓ)).mpr hℓ_lt
    have hN1 : (N : k) = 1 := by
      simp [N, hℓ0]
    exact one_ne_zero (hN1.symm.trans hN0)
  have hle := Fintype.card_le_of_injective res hinj
  rw [Fintype.card_coe, hP_card] at hle
  have hℓ2 : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
  have hN_gt : Fintype.card k < N := by
    dsimp [N]
    nlinarith
  omega

/-- **Crystalline `IsGoodAt` and `PolyKillsAt` at `wE ∣ u ∣ ℓ`** from a proper charted variety
`Y → Spec R` carrying a degree-2 congruence cover `W → Y` and an `IsEigenQuotient` `(r, F)` on
`H^n(Y_Ω, ℚ_ℓ)`. -/
theorem carayol_good_and_polyKillsAt_of_eigenQuotient_at_ell {ℓ : ℕ} [New.ThePrime ℓ]
    {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {E : Type} [Field E] [NumberField E] [Algebra F E] [Algebra E New.Ω]
    [IsScalarTower F E New.Ω]
    {R : Subalgebra (𝓞 E) E} [IsNoetherianRing R]
    {u : New.FinPlace F} (hu_ell : (ℓ : 𝓞 F) ∈ u.asIdeal)
    {wE : New.FinPlace E} (hwE_below : wE.below F = u) (hwE_q : wE.q = u.q)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A wE)
    (hR : ∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A)
    {W Y : Over (Spec (CommRingCat.of R))}
    [New.Variety.IsCharted Y (CommRingCat.of R)] [New.Variety.IsCharted Y (CommRingCat.of New.Ω)]
    [IsProper Y.hom] [IsProper W.hom] [New.Variety.IsCharted W (CommRingCat.of New.Ω)]
    {ιT ιS : Type} [Fintype ιT] [Fintype ιS]
    (π₁ : W ⟶ Y) (uT : ιT → (W ⟶ Y)) (uS : ιS → (W ⟶ Y)) (n : ℕ)
    (h_inj : Function.Injective
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).map π₁.op).hom)
    (T_u S_u : Module.End ℚ_[ℓ]
      ((New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op Y)))
    (hT : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n π₁ uT T_u)
    (hS : IsCorrespondenceOperator (ℓ := ℓ) (CommRingCat.of R) New.Ω n π₁ uS S_u)
    (h_cong : ∀ f : ℕ, wE.q = ℓ ^ f →
      New.Variety.CongruenceRelation (carayolLegMult (ℓ ^ f))
        {r : CommRingCat.of R | A.valuation (algebraMap (CommRingCat.of R) New.Ω r) < 1}
        ℓ (fun idx ↦ carayolLegExp idx * f) (carayolLegMap π₁ uT uS))
    {N : ℕ} {r : New.GalRep ℓ E (Fin N)} {aT aS : PadicAlgCl ℓ}
    {Fmap : (New.Variety.ellAdicCohom (ℓ := ℓ) (CommRingCat.of R) New.Ω n).obj (.op Y) →ₗ[ℚ_[ℓ]]
      Fin N → PadicAlgCl ℓ}
    (h_eig : New.Variety.IsEigenQuotient
      (fun _ : Unit ↦ New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
        (New.decompGroup Gal(New.Ω/E) A) Y n)
      (fun _ : Unit ↦ carayolSlotOp T_u S_u) (carayolSlotVal aT aS)
      (r.comp (New.decompGroup Gal(New.Ω/E) A).subtype) (fun _ : Unit ↦ Fmap)) :
    New.GaloisRep.IsGoodAt r A ∧
    ∀ s : Gal(New.Ω/E), New.IsFrob A wE.q s⁻¹ →
      New.GaloisRep.PolyKillsAt r A s (carayolHeckePoly u.q aT aS) := by
  have hA_u : New.IsPlaceOver A u := hwE_below ▸ hA.isPlaceOver_below
  have hℓ_lt : A.valuation ℓ < 1 := hA_u.valuation_natCast_lt_one_iff.mpr hu_ell
  have h_crys [New.GaloisRep.PadicPlaceEmbedding E A ℓ] :
      New.Period.IsCrystalline
        (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
          (New.decompGroup Gal(New.Ω/E) A) Y n) :=
    (New.Variety.ellAdicCohom.isCrystalline_and_linearFrob_rel E hR n (W := Y) (ι := Empty)
      Empty.elim Empty.elim Empty.elim Empty.elim
      (fun _ _ _ _ _ ↦ Fintype.sum_empty _) (fun i ↦ Empty.elim i)).1
  refine ⟨⟨fun hℓ ↦ absurd hℓ hℓ_lt.ne, fun [New.GaloisRep.PadicPlaceEmbedding E A ℓ] ↦
      carayol_isCrystalline_of_isEigenQuotient h_eig (fun _ ↦ h_crys)⟩,
    fun s hs ↦ ⟨fun hℓ ↦ absurd hℓ hℓ_lt.ne, fun {L hs' f} h_weil ↦ ?_⟩⟩
  have hf : wE.q = ℓ ^ f := by
    have : Infinite (IsLocalRing.ResidueField (New.intQpBar ℓ)) :=
      infinite_residueField_intQpBar ℓ <| by
        simpa [map_natCast] using New.comap_apply_lt_one_iff.mp
          (by rw [L.inducesPlace.1.1]; exact hℓ_lt : ((New.intQpBar ℓ).comap L.e).valuation ℓ < 1)
    exact (by rw [← map_inv]; exact L.isFrob_iff.mpr hs :
      New.IsFrob (New.intQpBar ℓ) wE.q (L.toGp ⟨s, hs'⟩)⁻¹).exponent_eq h_weil
  refine isKilledBy_carayolHeckePoly_of_isEigenQuotient h_eig (fun _ ↦ h_crys) h_weil
    fun _ y ↦ ?_
  have h_es := carayol_eichler_shimura_at_ell E hR π₁ uT uS n h_inj T_u S_u hT hS
    (h_cong f hf) h_weil y
  rwa [← hwE_q, hf]

/-- Upgrades `carayolCurveGalRepData_of_symplectic` so that `h_ell` only requires `OccursIn`
Hodge–Tate jumps `{0, k - 1}` (automatically pinned to exact `HasJumpsAt` for `k ≥ 2`). -/
theorem carayolCurveGalRepData_of_symplectic_occursIn {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra F E] [Algebra E New.Ω]
    [IsScalarTower F E New.Ω]
    {D : QuatAlg F} {τ₀ : InfinitePlace F} {k : ℕ} (hk : 2 ≤ k) {w : QuatWeight F}
    {S : Finset (New.FinPlace F)} {a_T a_S : New.FinPlace F → ℂ}
    {V : Type} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    (P : CarayolSymplecticPairing (PadicAlgCl ℓ) Gal(New.Ω/E) V)
    (b : Module.Basis (Fin 2) (PadicAlgCl ℓ) V)
    (hcont : Continuous (P.toGL2 b))
    (h_away :
      ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v → v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ wE : New.FinPlace E, wE.below F = v → star wE ≠ wE → wE.q = v.q →
          ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
            (∀ g ∈ New.inertiaGroup Gal(New.Ω/E) A, P.toGL2 b g = 1) ∧
            (∀ s : Gal(New.Ω/E), New.IsFrob A wE.q s⁻¹ →
              (P.similitude s : PadicAlgCl ℓ) = New.ιℓ ((v.q : ℂ) * a_S v) ∧
              Polynomial.aeval (P.rep s)
                (carayolHeckePoly v.q (New.ιℓ (a_T v)) (New.ιℓ (a_S v))) = 0))
    (h_ell :
      ∀ (ρss : New.GalRep ℓ E (Fin 2)),
        (∀ g : Gal(New.Ω/E), (ρss g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace =
          (P.toGL2 b g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace) →
        ∀ u : New.FinPlace F, (ℓ : 𝓞 F) ∈ u.asIdeal →
          New.inducedPrime (p := ℓ) τ₀.embedding = u →
          D.IsSplitAtFinPlace u → u ∉ S →
          (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u →
            w.k τ = k ∧ w.detPow τ = 0) →
          ∀ wE : New.FinPlace E, wE.below F = u → star wE ≠ wE → wE.q = u.q →
            ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
              New.GaloisRep.IsGoodAt ρss A ∧
              New.GaloisRep.JumpsRelAt ρss A New.GaloisRep.OccursIn
                (fun _ ↦ carayolJumpPair k) ∧
              ∀ s : Gal(New.Ω/E), New.IsFrob A wE.q s⁻¹ →
                New.GaloisRep.PolyKillsAt ρss A s
                  (carayolHeckePoly u.q (New.ιℓ (a_T u)) (New.ιℓ (a_S u)))) :
    Nonempty (CarayolCurveGalRepData ℓ F E D τ₀ k w S a_T a_S) := by
  refine carayolCurveGalRepData_of_symplectic P b hcont h_away
    fun ρss htr u hu_ell hu_ind hu_split hu_S hu_wt wE hwE_below hwE_star hwE_q A hA ↦ ?_
  obtain ⟨hgood, hocc, hkills⟩ :=
    h_ell ρss htr u hu_ell hu_ind hu_split hu_S hu_wt wE hwE_below hwE_star hwE_q A hA
  exact ⟨hgood, carayol_hasJumpsAt_of_occursIn_fin2 hgood hk hocc, hkills⟩

/-- Direct assembly of `CarayolCurveGalRepData` when `P.toGL2 b` is already `New.IsTraceNondeg`,
bypassing semisimplification. -/
theorem carayolCurveGalRepData_of_symplectic_traceNondeg {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ]
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra F E] [Algebra E New.Ω]
    [IsScalarTower F E New.Ω]
    {D : QuatAlg F} {τ₀ : InfinitePlace F} {k : ℕ} (hk : 2 ≤ k) {w : QuatWeight F}
    {S : Finset (New.FinPlace F)} {a_T a_S : New.FinPlace F → ℂ}
    {V : Type} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    (P : CarayolSymplecticPairing (PadicAlgCl ℓ) Gal(New.Ω/E) V)
    (b : Module.Basis (Fin 2) (PadicAlgCl ℓ) V)
    (hcont : Continuous (P.toGL2 b))
    (hnondeg : New.IsTraceNondeg (P.toGL2 b))
    (h_away :
      ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v → v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ wE : New.FinPlace E, wE.below F = v → star wE ≠ wE → wE.q = v.q →
          ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
            (∀ g ∈ New.inertiaGroup Gal(New.Ω/E) A, P.toGL2 b g = 1) ∧
            (∀ s : Gal(New.Ω/E), New.IsFrob A wE.q s⁻¹ →
              (P.similitude s : PadicAlgCl ℓ) = New.ιℓ ((v.q : ℂ) * a_S v) ∧
              Polynomial.aeval (P.rep s)
                (carayolHeckePoly v.q (New.ιℓ (a_T v)) (New.ιℓ (a_S v))) = 0))
    (h_ell :
      ∀ u : New.FinPlace F, (ℓ : 𝓞 F) ∈ u.asIdeal →
        New.inducedPrime (p := ℓ) τ₀.embedding = u →
        D.IsSplitAtFinPlace u → u ∉ S →
        (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u →
          w.k τ = k ∧ w.detPow τ = 0) →
        ∀ wE : New.FinPlace E, wE.below F = u → star wE ≠ wE → wE.q = u.q →
          ∀ A : New.ClosurePlace, New.IsPlaceOver A wE →
            New.GaloisRep.IsGoodAt (P.toGL2 b) A ∧
            New.GaloisRep.JumpsRelAt (P.toGL2 b) A New.GaloisRep.OccursIn
              (fun _ ↦ carayolJumpPair k) ∧
            ∀ s : Gal(New.Ω/E), New.IsFrob A wE.q s⁻¹ →
              New.GaloisRep.PolyKillsAt (P.toGL2 b) A s
                (carayolHeckePoly u.q (New.ιℓ (a_T u)) (New.ιℓ (a_S u)))) :
    Nonempty (CarayolCurveGalRepData ℓ F E D τ₀ k w S a_T a_S) := by
  refine ⟨⟨P.toGL2 b, hcont, hnondeg,
    fun v hv_split hv_S hv_ell wE hwE_below hwE_star hwE_q A hA ↦ ?_,
    fun u hu_ell hu_ind hu_split hu_S hu_wt wE hwE_below hwE_star hwE_q A hA ↦ ?_⟩⟩
  · obtain ⟨h_in, h_frob⟩ := h_away v hv_split hv_S hv_ell wE hwE_below hwE_star hwE_q A hA
    refine ⟨h_in, fun s hs ↦ ?_⟩
    obtain ⟨hsim, hkill⟩ := h_frob s hs
    have hsim' : (P.similitude s : PadicAlgCl ℓ) = (v.q : PadicAlgCl ℓ) * New.ιℓ (a_S v) := by
      simpa [map_mul, map_natCast] using hsim
    obtain ⟨htr, hdet, -⟩ :=
      P.trace_det_charpoly_of_heckePoly b s v.q (New.ιℓ (a_T v)) (New.ιℓ (a_S v)) hsim' hkill
    refine ⟨htr, hdet.trans ?_⟩
    rw [← map_natCast New.ιℓ v.q, ← map_mul]
  · obtain ⟨hgood, hocc, hkills⟩ :=
      h_ell u hu_ell hu_ind hu_split hu_S hu_wt wE hwE_below hwE_star hwE_q A hA
    exact ⟨hgood, carayol_hasJumpsAt_of_occursIn_fin2 hgood hk hocc, hkills⟩

/-- `CarayolSymplecticRealizationProp` implies `CarayolCMRealizationProp`. -/
theorem carayolCMRealization_of_symplecticRealization
    (h : CarayolSymplecticRealizationProp) : CarayolCMRealizationProp := by
  intro ℓ _ _ F _ _ _ _ hdeg D τ₀ hsplit hindef hram φ k hk w hw_ge hw_wt 𝒪 K hK_open hK_le
    S hK_max f_D hf_D hf_ne a_T a_S ha_T ha_S d _ hchi
  have : NumberField.IsCMField (cmCompositum F d) := cmCompositum_isCMField F d
  obtain ⟨V, _, _, P, b, hcont, h_away, h_ell⟩ :=
    h ℓ F hdeg D τ₀ hsplit hindef hram φ k hk w hw_ge hw_wt 𝒪 K hK_open hK_le
      S hK_max f_D hf_D hf_ne a_T a_S ha_T ha_S d hchi
  exact carayolCurveGalRepData_of_symplectic_occursIn hk P b hcont h_away h_ell

/-- **End-to-end Stage 3B reduction**: `CarayolSymplecticRealizationProp` implies
`CarayolShimuraProp` (`G-#3a`). -/
theorem carayolShimura_of_symplecticRealization
    (h : CarayolSymplecticRealizationProp) : CarayolShimuraProp :=
  carayolShimura_of_cmRealization (carayolCMRealization_of_symplecticRealization h)

end EndToEndAssembly

end Lib.HilbertGalois.Carayol
