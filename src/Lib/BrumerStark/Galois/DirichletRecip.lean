module

public import Lib.BrumerStark.Galois.ArtinRecipChar
public import Lib.BrumerStark.Galois.DetCyclotomic
public import Lib.BrumerStark.Galois.DirichletConst
public import Lib.BrumerStark.Galois.LocalNormProd
public import Lib.BrumerStark.Galois.TameLocalArtin
import Lib.ClassField.Global.ArtinReciprocity
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Global Artin Reciprocity to Dirichlet Unit-Product Bridge

Used in `Irreducibility` (over totally real `F`) and `RibetWrench` (over a quadratic extension
`L / F`): converts local cyclotomic exponents at `v ∣ ℓ` of an `𝔪`-adically continuous character
`χ : Gal(New.Ω/K) →* O'ˣ` (with tame ramification outside `ℓ`) into a global Dirichlet
unit-product identity `∏_{σ : K →+* ℂ} σ(ε)^{w(v_σ) · N} = 1`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NumberField

namespace Lib.BrumerStark.Galois

/-- Global Artin reciprocity + local cyclotomic norm product: if an `𝔪`-adically continuous
character `χ : Gal(New.Ω/K) →* O'ˣ` is unramified outside `{v ∣ ℓ} ∪ S_tame` (with every
`v ∈ S_tame` prime to `ℓ`) and at every `v ∣ ℓ` satisfies `(χ g : O') ^ M = ε_ℓ(g) ^ (w v * M)` on
`I_{placeOver v}`, then there exists `N > 0` such that every global unit `ε : (𝓞 K)ˣ` satisfies
`∏ σ : K →+* ℂ, σ(ε) ^ (w (placeOfEmb (ιp ∘ σ)) * N) = 1`. -/
theorem exists_dirichlet_unit_prod_eq_one_of_local_cyc {ℓ : ℕ} [Fact ℓ.Prime]
    {K O' : Type} [Field K] [NumberField K] [Algebra K New.Ω]
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (ιp : ℂ ≃+* PadicAlgCl ℓ)
    {χ : Gal(New.Ω/K) →* O'ˣ} (hχ : IsAdicContinuousChar χ)
    (S_tame : Finset (New.FinPlace K)) (hStame : ∀ v ∈ S_tame, (ℓ : 𝓞 K) ∉ v.asIdeal)
    (hunr : ∀ v : New.FinPlace K, (ℓ : 𝓞 K) ∉ v.asIdeal → v ∉ S_tame →
      ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
        ∀ g ∈ New.inertiaGroup Gal(New.Ω/K) A, χ g = 1)
    {M : ℕ} (hM : 0 < M) (w : New.FinPlace K → ℕ)
    (hloc_ℓ : ∀ v : New.FinPlace K, (ℓ : 𝓞 K) ∈ v.asIdeal →
      ∀ g ∈ New.inertiaGroup Gal(New.Ω/K) (New.placeOver v),
        (χ g : O') ^ M =
          algebraMap ℤ_[ℓ] O' ((New.cyclotomicChar New.Ω ℓ g : ℤ_[ℓ]) ^ (w v * M))) :
    ∃ N : ℕ, 0 < N ∧ ∀ ε : (𝓞 K)ˣ,
      ∏ σ : K →+* ℂ, (σ ((ε : 𝓞 K) : K)) ^ ((w (New.placeOfEmb (ιp.toRingHom.comp σ)) : ℤ) * (N : ℤ)) = 1 := by
  classical
  obtain ⟨j, _, hj_comp⟩ := exists_padicAlgCl_hom_of_finite_padicInt ℓ O'
  let S_ℓ : Finset (New.FinPlace K) := (New.finite_natCast_mem (K := K) ℓ).toFinset
  have hmem_Sℓ (v : New.FinPlace K) : v ∈ S_ℓ ↔ (ℓ : 𝓞 K) ∈ v.asIdeal := by simp [S_ℓ]
  have hdisj : Disjoint S_ℓ S_tame := Finset.disjoint_left.mpr fun v hv1 hv2 ↦
    hStame v hv2 ((hmem_Sℓ v).mp hv1)
  have hfinO : Finite (IsLocalRing.ResidueField O') := finite_residueField_of_finite_padicInt ℓ O'
  have hqO_pos : 0 < Nat.card (IsLocalRing.ResidueField O') - 1 := by
    let _ : Fintype (IsLocalRing.ResidueField O') := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]; exact Nat.sub_pos_of_lt Fintype.one_lt_card
  let e : S_tame → ℕ := fun v ↦ (v.1.q - 1) * (Nat.card (IsLocalRing.ResidueField O') - 1)
  have he_pos : ∀ v : S_tame, 0 < e v := fun v ↦ Nat.mul_pos v.1.q_sub_one_pos hqO_pos
  have he_kill : ∀ (v : S_tame) (x : (New.LocField v.1)ˣ), Valued.v x.1 = 1 →
      (charLift hχ (New.artinAt Gal(New.Ω/K) v.1 x)) ^ e v = 1 := fun v x hx ↦
    tame_artinAt_pow_eq_one hχ (hStame v.1 v.2) x hx
  let N_tame : ℕ := ∏ v : S_tame, e v
  have hNtame_pos : 0 < N_tame := Finset.prod_pos fun v _ ↦ he_pos v
  let N : ℕ := 2 * (M * N_tame)
  refine ⟨N, by positivity, fun ε ↦ ?_⟩
  let x : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom (ε ^ 2)
  have hx_pos : New.IsTotallyPositive x.1 := fun φ ↦ by
    have hε0 : φ ((ε : 𝓞 K) : K) ≠ 0 := by
      have : ((ε : 𝓞 K) : K) ≠ 0 := by simp
      exact (map_ne_zero_iff φ φ.injective).mpr this
    have hx_val : φ x.1 = φ ((ε : 𝓞 K) : K) ^ 2 := by
      simp [x, Units.val_pow_eq_pow_val]
    rw [hx_val]; exact sq_pos_of_ne_zero hε0
  have hx_val : ∀ v : New.FinPlace K, Valued.v (algebraMap K (New.LocField v) x.1) = 1 := fun v ↦ by
    have hu : (x.1 : K) = algebraMap (𝓞 K) K ((ε ^ 2 : (𝓞 K)ˣ) : 𝓞 K) := rfl
    have hle : Valued.v (algebraMap K (New.LocField v) x.1) ≤ 1 := by
      rw [hu, New.v_algebraMap_eq_intValuation]; exact HeightOneSpectrum.intValuation_le_one v _
    have hinv_le : Valued.v (algebraMap K (New.LocField v) (x⁻¹ : Kˣ).1) ≤ 1 := by
      have hi : ((x⁻¹ : Kˣ).1 : K) = algebraMap (𝓞 K) K (((ε ^ 2)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by
        simp [x]
      rw [hi, New.v_algebraMap_eq_intValuation]; exact HeightOneSpectrum.intValuation_le_one v _
    have hmul : Valued.v (algebraMap K (New.LocField v) x.1) *
        Valued.v (algebraMap K (New.LocField v) (x⁻¹ : Kˣ).1) = 1 := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    exact le_antisymm hle (by
      by_contra hlt
      have h1 : Valued.v (algebraMap K (New.LocField v) x.1) *
          Valued.v (algebraMap K (New.LocField v) (x⁻¹ : Kˣ).1) < 1 := by
        calc _ ≤ Valued.v (algebraMap K (New.LocField v) x.1) * 1 :=
              mul_le_mul_of_nonneg_left hinv_le zero_le
          _ = Valued.v (algebraMap K (New.LocField v) x.1) := mul_one _
          _ < 1 := not_le.mp hlt
      exact h1.ne hmul)
  have hartin : charLift hχ (New.artinMap Gal(New.Ω/K) (New.principalIdele x)) = 1 := by
    rw [New.artinMap_principalIdele_eq_one_of_isTotallyPositive hx_pos, map_one]
  have hprod_all := charLift_artinMap_eq_prod hχ (S_ℓ ∪ S_tame) (New.principalIdele x)
    (fun v _ ↦ hx_val v)
    (fun v hv ↦ hunr v (fun hℓ ↦ hv (Finset.mem_union_left _ ((hmem_Sℓ v).mpr hℓ)))
      (fun ht ↦ hv (Finset.mem_union_right _ ht)))
  rw [hartin, Finset.prod_union hdisj] at hprod_all
  have hpow1 : (∏ v ∈ S_ℓ, charLift hχ (New.artinAt Gal(New.Ω/K) v (New.ideleAt v (New.principalIdele x))) ^
      (M * N_tame)) = 1 := by
    have h1 := congrArg (· ^ (M * N_tame)) hprod_all.symm
    rw [one_pow, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow] at h1
    have htame1 : (∏ v ∈ S_tame,
        charLift hχ (New.artinAt Gal(New.Ω/K) v (New.ideleAt v (New.principalIdele x))) ^ (M * N_tame)) = 1 := by
      refine Finset.prod_eq_one fun v hv ↦ ?_
      have hdvd : e ⟨v, hv⟩ ∣ M * N_tame :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem e (Finset.mem_univ ⟨v, hv⟩)) M
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, pow_mul, he_kill ⟨v, hv⟩ (New.ideleAt v (New.principalIdele x)) (hx_val v), one_pow]
    rwa [htame1, mul_one] at h1
  have hterm : ∀ v ∈ S_ℓ,
      j (((charLift hχ (New.artinAt Gal(New.Ω/K) v (New.ideleAt v (New.principalIdele x))) ^
          (M * N_tame) : O'ˣ) : O')) =
        ιp (∏ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ ↦ New.placeOfEmb (ιp.toRingHom.comp σ) = v),
          (σ ((ε : 𝓞 K) : K)) ^ ((w v : ℤ) * (N : ℤ))) := fun v hv ↦ by
    have hvℓ : (ℓ : 𝓞 K) ∈ v.asIdeal := (hmem_Sℓ v).mp hv
    obtain ⟨g, hg_ine, hg_art⟩ :=
      v.isPlaceOver_placeOver.exists_mem_inertiaGroup_localArtin_eq (Γ := Gal(New.Ω/K))
        (x := New.ideleAt v (New.principalIdele x)) (hx_val v)
    have hart_eq := v.isPlaceOver_placeOver.artinAt_eq_of_localArtin_eq hg_art
    have hχg := hloc_ℓ v hvℓ g hg_ine
    have hLHS : j (((charLift hχ (New.artinAt Gal(New.Ω/K) v (New.ideleAt v (New.principalIdele x))) ^
          (M * N_tame) : O'ˣ) : O')) =
        (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)
          (charLift (isAdicContinuousChar_cyclotomicChar ℓ K)
            (New.artinAt Gal(New.Ω/K) v (New.ideleAt v (New.principalIdele x))) : ℤ_[ℓ])) ^
          (w v * (M * N_tame)) := by
      rw [hart_eq, charLift_mk, charLift_mk, Units.val_pow_eq_pow_val, pow_mul, hχg,
        map_pow, hj_comp, map_pow, ← pow_mul, mul_assoc]
    rw [hLHS, cyclotomicChar_artinAt_principalIdele ιp hvℓ x (hx_val v), ← map_pow, ← Finset.prod_pow]
    congr 1; refine Finset.prod_congr rfl fun σ _ ↦ ?_
    have hσx : σ x.1 = σ ((ε : 𝓞 K) : K) ^ 2 := by simp [x, Units.val_pow_eq_pow_val]
    rw [hσx, ← pow_mul, ← Int.natCast_mul, zpow_natCast]; congr 1; dsimp only [N]; ring
  have hj1 : ιp 1 = ιp (∏ v ∈ S_ℓ,
      ∏ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ ↦ New.placeOfEmb (ιp.toRingHom.comp σ) = v),
        (σ ((ε : 𝓞 K) : K)) ^ ((w v : ℤ) * (N : ℤ))) := by
    calc ιp 1 = j ((1 : O'ˣ) : O') := by simp
      _ = j (((∏ v ∈ S_ℓ, charLift hχ (New.artinAt Gal(New.Ω/K) v (New.ideleAt v (New.principalIdele x))) ^
            (M * N_tame) : O'ˣ) : O')) := by rw [hpow1]
      _ = ∏ v ∈ S_ℓ, j (((charLift hχ (New.artinAt Gal(New.Ω/K) v (New.ideleAt v (New.principalIdele x))) ^
            (M * N_tame) : O'ˣ) : O')) :=
          map_prod (j.toMonoidHom.comp (Units.coeHom O')) _ S_ℓ
      _ = ∏ v ∈ S_ℓ, ιp (∏ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ ↦ New.placeOfEmb (ιp.toRingHom.comp σ) = v),
            (σ ((ε : 𝓞 K) : K)) ^ ((w v : ℤ) * (N : ℤ))) := Finset.prod_congr rfl hterm
      _ = _ := (map_prod ιp _ _).symm
  have hC1 : (∏ v ∈ S_ℓ,
      ∏ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ ↦ New.placeOfEmb (ιp.toRingHom.comp σ) = v),
        (σ ((ε : 𝓞 K) : K)) ^ ((w v : ℤ) * (N : ℤ))) = 1 :=
    (ιp.injective hj1).symm
  rw [← hC1]
  have hfib := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (K →+* ℂ)))
    (t := S_ℓ) (g := fun σ : K →+* ℂ ↦ New.placeOfEmb (ιp.toRingHom.comp σ))
    (fun σ _ ↦ (hmem_Sℓ _).mpr (New.natCast_mem_placeOfEmb (ιp.toRingHom.comp σ)))
    (f := fun σ : K →+* ℂ ↦ (σ ((ε : 𝓞 K) : K)) ^ ((w (New.placeOfEmb (ιp.toRingHom.comp σ)) : ℤ) * (N : ℤ)))
  rw [← hfib]
  refine Finset.prod_congr rfl fun v _ ↦ Finset.prod_congr rfl fun σ hσ ↦ ?_
  rw [(Finset.mem_filter.mp hσ).2]

end Lib.BrumerStark.Galois
