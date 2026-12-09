module

public import Lib.BrumerStark.Ribet.CocycleDefs
import Lib.BrumerStark.Ribet.GlueEigensystems
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.ClassField.Places.DecompositionCompletion
import Lib.ClassField.Places.LocalFields
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local Quotient Character `η_v` and Top-Left Relation at `v ∣ ℓ` (DK §9.2 eq. (116), §9.4)

Analyzes the `ℓ`-ordinary local structure of `ρDiag` at every prime `v ∣ ℓ`:

* `etaLoc` and `etaLoc_spec`: the unramified local quotient character `η_v` on `G_{F,v}`;
* `exists_frob_at_p`: existence of an arithmetic Frobenius at `New.placeOver v`;
* `b_eq_A_div_C_mul` (DK eq. (116), `dk.txt L3743–3749`):
  `b(g) η_v(g) = (A_v / C_v) (ψ(g) ε_cyc^{k-1}(g) - a(g) η_v(g))`;
* `etaLoc_sub_one_mem_I_Sram` (DK `dk.txt L3861–3862`): at `v ∈ Sram`, `η_v(g) ∈ 𝕋_𝔐` and
  `η_v(g) ≡ 1 (mod I_sub)`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra Matrix IsMulCommutative Pointwise

namespace Lib.BrumerStark.Ribet

section LocalAtP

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

/-- The `(1, 1)` entry `η_v(g)` of `M_v⁻¹ ρDiag(g) M_v` for `g ∈ decompGroup (placeOver v)`
(DK (114)–(115), `dk.txt L3709–3740`). -/
def etaLoc (W : WrenchData E G) (v : HeightOneSpectrum (𝓞 F)) (hv : (ℓ : 𝓞 F) ∈ v.asIdeal)
    (g : New.decompGroup Gal(New.Ω/F) (New.placeOver v)) : TotalFrac G :=
  ((((W.M_loc v hv)⁻¹ : GL (Fin 2) (TotalFrac G)) : Matrix (Fin 2) (Fin 2) (TotalFrac G)) *
    (W.ρDiag g.1 : Matrix (Fin 2) (Fin 2) (TotalFrac G)) *
    (W.M_loc v hv : Matrix (Fin 2) (Fin 2) (TotalFrac G))) 1 1

/-- The conjugated local representation `g ↦ M_v⁻¹ ρDiag(g) M_v` on `decompGroup (placeOver v)`. -/
private def localConj (W : WrenchData E G) (v : HeightOneSpectrum (𝓞 F))
    (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) :
    New.decompGroup Gal(New.Ω/F) (New.placeOver v) →* GL (Fin 2) (TotalFrac G) where
  toFun g := (W.M_loc v hv)⁻¹ * W.ρDiag g.1 * W.M_loc v hv
  map_one' := by simp
  map_mul' a b := by simp [mul_assoc]

private lemma localConj_evalHom (W : WrenchData E G) (v : HeightOneSpectrum (𝓞 F))
    (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) (g : New.decompGroup Gal(New.Ω/F) (New.placeOver v))
    (f : G.Mbar) (i j : Fin 2) :
    TotalFrac.evalHom f (((localConj W v hv g : GL (Fin 2) (TotalFrac G)) :
        Matrix (Fin 2) (Fin 2) (TotalFrac G)) i j) =
      conjByGL (TotalFrac.evalGL f (W.Q * W.M_loc v hv)) (repMatrixK (G.ρ f) g.1) i j := by
  have hM : ((localConj W v hv g : GL (Fin 2) (TotalFrac G)) :
        Matrix (Fin 2) (Fin 2) (TotalFrac G)) =
      (((W.Q * W.M_loc v hv)⁻¹ : GL (Fin 2) (TotalFrac G)) : Matrix (Fin 2) (Fin 2) (TotalFrac G)) *
        (ρProd G g.1 : Matrix (Fin 2) (Fin 2) (TotalFrac G)) *
        ((W.Q * W.M_loc v hv : GL (Fin 2) (TotalFrac G)) : Matrix (Fin 2) (Fin 2) (TotalFrac G)) := by
    simp only [localConj, MonoidHom.coe_mk, OneHom.coe_mk, W.ρDiag_apply,
      mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  have hmap : ∀ X : GL (Fin 2) (TotalFrac G),
      ((X : Matrix (Fin 2) (Fin 2) (TotalFrac G)).map (TotalFrac.evalHom f)) =
        (TotalFrac.evalGL f X : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) := fun _ ↦ rfl
  have hρ : ((ρProd G g.1 : Matrix (Fin 2) (Fin 2) (TotalFrac G)).map (TotalFrac.evalHom f)) =
      repMatrixK (G.ρ f) g.1 := by
    ext a b; rfl
  change (((localConj W v hv g : GL (Fin 2) (TotalFrac G)) :
    Matrix (Fin 2) (Fin 2) (TotalFrac G)).map (TotalFrac.evalHom f)) i j = _
  rw [hM, Matrix.map_mul, Matrix.map_mul, hmap ((W.Q * W.M_loc v hv)⁻¹),
    hmap (W.Q * W.M_loc v hv), hρ, map_inv]
  rfl

private lemma localConj_one_zero (W : WrenchData E G) (v : HeightOneSpectrum (𝓞 F))
    (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) (g : New.decompGroup Gal(New.Ω/F) (New.placeOver v)) :
    ((localConj W v hv g : GL (Fin 2) (TotalFrac G)) :
      Matrix (Fin 2) (Fin 2) (TotalFrac G)) 1 0 = 0 := by
  ext f
  change TotalFrac.evalHom f (((localConj W v hv g : GL (Fin 2) (TotalFrac G)) :
    Matrix (Fin 2) (Fin 2) (TotalFrac G)) 1 0) = 0
  rw [localConj_evalHom]
  exact (W.M_loc_ordinary v hv f g.1 g.2).1

/-- Existence of an arithmetic Frobenius at `New.placeOver v` in `Gal(New.Ω/F)`
(from `New.IsLocalGalois.exists_isFrob`). -/
theorem exists_frob_at_p (v : HeightOneSpectrum (𝓞 F)) :
    ∃ σ ∈ New.decompGroup Gal(New.Ω/F) (New.placeOver v),
      New.IsFrob (New.placeOver v) (Ideal.absNorm v.asIdeal) σ := by
  let _ := ‹NumberField.IsTotallyReal F›
  obtain ⟨σ, hσ⟩ := (New.FinPlace.isPlaceOver_placeOver v).exists_isFrob Gal(New.Ω/F)
  exact ⟨σ, hσ.mem_decompGroup, hσ⟩

/-- Properties of the local quotient character `η_v`: unit-valued, multiplicative on the
decomposition group, trivial on inertia, and equal to `U_v` on arithmetic Frobenii
(DK (114), `dk.txt L3709–3713`). -/
theorem etaLoc_spec (W : WrenchData E G) (v : HeightOneSpectrum (𝓞 F))
    (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) :
    (∀ g, IsUnit (etaLoc W v hv g)) ∧
    (∀ g₁ g₂, etaLoc W v hv (g₁ * g₂) = etaLoc W v hv g₁ * etaLoc W v hv g₂) ∧
    (∀ g : New.decompGroup Gal(New.Ω/F) (New.placeOver v),
      g.1 ∈ New.inertiaGroup Gal(New.Ω/F) (New.placeOver v) → etaLoc W v hv g = 1) ∧
    (∀ g : New.decompGroup Gal(New.Ω/F) (New.placeOver v),
      New.IsFrob (New.placeOver v) (Ideal.absNorm v.asIdeal) g.1 →
      etaLoc W v hv g = algebraMap E.Ttilde (TotalFrac G) (E.U v)) := by
  have heta (g : New.decompGroup Gal(New.Ω/F) (New.placeOver v)) :
      etaLoc W v hv g = ((localConj W v hv g : GL (Fin 2) (TotalFrac G)) :
        Matrix (Fin 2) (Fin 2) (TotalFrac G)) 1 1 := rfl
  have hmul (g₁ g₂ : New.decompGroup Gal(New.Ω/F) (New.placeOver v)) :
      etaLoc W v hv (g₁ * g₂) = etaLoc W v hv g₁ * etaLoc W v hv g₂ := by
    rw [heta, heta, heta, map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      localConj_one_zero W v hv g₁, zero_mul, zero_add]
  refine ⟨fun g ↦ isUnit_iff_exists_inv.mpr ⟨etaLoc W v hv g⁻¹, ?_⟩, hmul, fun g hg ↦ ?_,
      fun g hg ↦ ?_⟩
  · rw [← hmul, mul_inv_cancel, heta, map_one]; rfl
  · rw [heta]; ext f
    change TotalFrac.evalHom f (((localConj W v hv g : GL (Fin 2) (TotalFrac G)) :
      Matrix (Fin 2) (Fin 2) (TotalFrac G)) 1 1) = 1
    rw [localConj_evalHom]; exact (W.M_loc_ordinary v hv f g.1 g.2).2.1 hg
  · rw [heta]; ext f
    change TotalFrac.evalHom f (((localConj W v hv g : GL (Fin 2) (TotalFrac G)) :
      Matrix (Fin 2) (Fin 2) (TotalFrac G)) 1 1) =
      algebraMap G.O' (FractionRing G.O') (G.eig f (E.U v))
    rw [localConj_evalHom]; exact (W.M_loc_ordinary v hv f g.1 g.2).2.2 hg

/-- **DK eq. (116)** (`dk.txt L3743–3749`): comparing the `(0, 0)` entries of
`ρDiag(g) M_v = M_v [[ψ ε_cyc^{k-1} η_v⁻¹, *], [0, η_v]]` yields
`b(g) η_v(g) = (A_v / C_v) (ψ(g) ε_cyc^{k-1}(g) - a(g) η_v(g))` for all `g ∈ G_{F,v}`. -/
theorem b_eq_A_div_C_mul (W : WrenchData E G) (v : HeightOneSpectrum (𝓞 F))
    (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) (g : New.decompGroup Gal(New.Ω/F) (New.placeOver v)) :
    W.b g.1 * etaLoc W v hv g =
      W.A_over_C v hv *
        (algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) (TotalFrac G)
            (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) g.1).val *
          TotalFrac.ofPadicIntHom G (epsPow E g.1).val -
          W.a g.1 * etaLoc W v hv g) := by
  let M : Matrix (Fin 2) (Fin 2) (TotalFrac G) := W.M_loc v hv
  let R : Matrix (Fin 2) (Fin 2) (TotalFrac G) := W.ρDiag g.1
  let C : Matrix (Fin 2) (Fin 2) (TotalFrac G) := (localConj W v hv g : GL (Fin 2) (TotalFrac G))
  have hMC : M * C = R * M := by
    have hC : C = (((W.M_loc v hv)⁻¹ : GL (Fin 2) (TotalFrac G)) :
        Matrix (Fin 2) (Fin 2) (TotalFrac G)) * R * M := by
      simp [C, M, R, localConj]
    rw [hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.one_mul]
  have h00 : M 0 0 * C 0 0 = W.a g.1 * M 0 0 + W.b g.1 * M 1 0 := by
    have h := congrFun (congrFun hMC 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, show C 1 0 = 0 from localConj_one_zero W v hv g,
      mul_zero, add_zero] at h
    dsimp only [R] at h
    dsimp only [WrenchData.a, WrenchData.b]
    exact h
  have hdetC : C.det =
      algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) (TotalFrac G)
          (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) g.1).val *
        TotalFrac.ofPadicIntHom G (epsPow E g.1).val := by
    have hdet_inv (X : GL (Fin 2) (TotalFrac G)) :
        (((X⁻¹ : GL (Fin 2) (TotalFrac G)) : Matrix (Fin 2) (Fin 2) (TotalFrac G)).det) *
          (X : Matrix (Fin 2) (Fin 2) (TotalFrac G)).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
    have hCdet : C.det = R.det := by
      change ((localConj W v hv g : GL (Fin 2) (TotalFrac G)) :
        Matrix (Fin 2) (Fin 2) (TotalFrac G)).det = R.det
      simp only [localConj, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, Matrix.det_mul]
      linear_combination R.det * hdet_inv (W.M_loc v hv)
    have hRdet : R.det = (ρProd G g.1 : Matrix (Fin 2) (Fin 2) (TotalFrac G)).det := by
      rw [show R = _ from W.ρDiag_apply g.1, Matrix.det_mul, Matrix.det_mul]
      linear_combination (ρProd G g.1 : Matrix (Fin 2) (Fin 2) (TotalFrac G)).det * hdet_inv W.Q
    rw [hCdet, hRdet, det_ρProd_eq]
  have hC00eta : C 0 0 * etaLoc W v hv g =
      algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) (TotalFrac G)
          (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) g.1).val *
        TotalFrac.ofPadicIntHom G (epsPow E g.1).val := by
    have hC11 : C 1 1 = etaLoc W v hv g := rfl
    rw [← hdetC, Matrix.det_fin_two, show C 1 0 = 0 from localConj_one_zero W v hv g,
      hC11, mul_zero, sub_zero]
  have hCinv : M 1 0 * (((W.C_isUnit v hv).unit⁻¹ : (TotalFrac G)ˣ) : TotalFrac G) = 1 :=
    (W.C_isUnit v hv).unit.mul_inv
  have hscaled : M 1 0 * (W.b g.1 * etaLoc W v hv g) =
      M 0 0 *
        (algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) (TotalFrac G)
            (psiGal (O := O) (G' := G') (χ := χ) (θ := θ) g.1).val *
          TotalFrac.ofPadicIntHom G (epsPow E g.1).val -
          W.a g.1 * etaLoc W v hv g) := by
    linear_combination -etaLoc W v hv g * h00 + M 0 0 * hC00eta
  calc W.b g.1 * etaLoc W v hv g
      = (((W.C_isUnit v hv).unit⁻¹ : (TotalFrac G)ˣ) : TotalFrac G) *
          (M 1 0 * (W.b g.1 * etaLoc W v hv g)) := by
            rw [← mul_assoc, mul_comm _ (M 1 0), hCinv, one_mul]
    _ = W.A_over_C v hv * _ := by rw [hscaled]; simp only [WrenchData.A_over_C, M]; ring

private lemma exists_denom_mat_fin_two {R : Type*} [CommRing R] [IsDomain R]
    (M : Matrix (Fin 2) (Fin 2) (FractionRing R)) :
    ∃ (d : R) (M' : Matrix (Fin 2) (Fin 2) R), d ≠ 0 ∧
      (algebraMap R (FractionRing R) d) • M = M'.map (algebraMap R (FractionRing R)) := by
  choose p hp using fun k : Fin 2 × Fin 2 ↦ IsLocalization.surj (nonZeroDivisors R) (M k.1 k.2)
  let d : R := ∏ k : Fin 2 × Fin 2, (p k).2.1
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ nonZeroDivisors.ne_zero (p k).2.2
  refine ⟨d, Matrix.of fun i j ↦ (p (i, j)).1 * ∏ k ∈ Finset.univ.erase (i, j), (p k).2.1, hd, ?_⟩
  ext i j
  have hprod : d = (p (i, j)).2.1 * ∏ k ∈ Finset.univ.erase (i, j), (p k).2.1 :=
    (Finset.mul_prod_erase Finset.univ (fun k ↦ (p k).2.1) (Finset.mem_univ (i, j))).symm
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.of_apply]
  rw [hprod, map_mul]
  calc (algebraMap R (FractionRing R) (p (i, j)).2.1 *
        algebraMap R (FractionRing R) (∏ k ∈ Finset.univ.erase (i, j), (p k).2.1)) * M i j
      = (M i j * algebraMap R (FractionRing R) (p (i, j)).2.1) *
          algebraMap R (FractionRing R) (∏ k ∈ Finset.univ.erase (i, j), (p k).2.1) := by ring
    _ = _ := by rw [hp (i, j), map_mul]

private lemma exists_maxIdeal_pow_le_span {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {y : R} (hy : y ≠ 0) :
    ∃ k : ℕ, IsLocalRing.maximalIdeal R ^ k ≤ Ideal.span {y} := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible hy hϖ
  exact ⟨k, by rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton.mpr hk.symm]⟩

/-- For `v ∈ Sram`, `η_v(g) ∈ 𝕋_𝔐` and `η_v(g) ≡ 1 (mod I_sub)` for all `g ∈ G_{F,v}`
(DK `dk.txt L3861–3862`, using `E.U_mem`, `E.φ_U`, and `New.IsLocalGalois.denseRange_frob_pow_mul_inertia`). -/
theorem etaLoc_sub_one_mem_I_Sram [IsDomain O] [IsDiscreteValuationRing O] [Module.Finite ℤ_[ℓ] O]
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ Sram)
    (g : New.decompGroup Gal(New.Ω/F) (New.placeOver v)) :
    ∃ t : E.Tsub,
      TotalFrac.ofTsubHom G t = etaLoc W v (mem_asIdeal_of_mem_Sram D hSram hv) g ∧
      t - 1 ∈ I_sub E := by
  have hvℓ : (ℓ : 𝓞 F) ∈ v.asIdeal := mem_asIdeal_of_mem_Sram D hSram hv
  let u : E.Tsub := ⟨E.U v, E.U_mem v hv⟩
  have hu_pow_mem (k : ℕ) : u ^ k - 1 ∈ I_sub E := by
    change E.φ ((u ^ k - 1 : E.Tsub) : E.Ttilde) = 0
    simp [u, E.φ_U v hv]
  obtain ⟨σ, hσ_mem, hσ_frob⟩ := exists_frob_at_p (F := F) v
  let σ' : New.decompGroup Gal(New.Ω/F) (New.placeOver v) := ⟨σ, hσ_mem⟩
  have hplace := New.FinPlace.isPlaceOver_placeOver (K := F) v
  let := hplace.isLocalGalois_decompGroup Gal(New.Ω/F)
  have hσ' : New.IsFrob (New.placeOver v)
      (New.residueCard (New.fixedFieldOf (New.decompGroup Gal(New.Ω/F) (New.placeOver v)))
        (New.placeOver v)) σ' := by
    rwa [hplace.residueCard_fixedFieldOf_decompGroup Gal(New.Ω/F)]
  have h_dense := (hplace.isLocalGalois_decompGroup Gal(New.Ω/F)).denseRange_frob_pow_mul_inertia hσ'
  have h_eta_dense (k : ℕ) (i : New.inertiaGroup
      (New.decompGroup Gal(New.Ω/F) (New.placeOver v)) (New.placeOver v)) :
      etaLoc W v hvℓ (σ' ^ k * (i : New.decompGroup Gal(New.Ω/F) (New.placeOver v))) =
        TotalFrac.ofTsubHom G (u ^ k) := by
    have hi : ((i : New.decompGroup Gal(New.Ω/F) (New.placeOver v)) : Gal(New.Ω/F)) ∈
        New.inertiaGroup Gal(New.Ω/F) (New.placeOver v) :=
      New.mem_inertiaGroup_iff.mpr
        ⟨(i : New.decompGroup Gal(New.Ω/F) (New.placeOver v)).2, (New.mem_inertiaGroup_iff.mp i.2).2⟩
    have heta := etaLoc_spec W v hvℓ
    rw [heta.2.1, heta.2.2.1 _ hi, mul_one]
    have hpow : ∀ m : ℕ, etaLoc W v hvℓ (σ' ^ m) = (etaLoc W v hvℓ σ') ^ m := fun m ↦ by
      induction m with
      | zero => rw [pow_zero, pow_zero]; exact heta.2.2.1 1 (one_mem _)
      | succ m ih => rw [pow_succ, pow_succ, heta.2.1, ih]
    rw [hpow, heta.2.2.2 σ' hσ_frob]
    change (TotalFrac.ofTtildeHom G (E.U v)) ^ k = TotalFrac.ofTsubHom G (u ^ k)
    rw [← map_pow]
    rfl
  have hℓ_ne : (ℓ : G.O') ≠ 0 := by
    have h0 : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
    have h1 : algebraMap ℤ_[ℓ] O (ℓ : ℤ_[ℓ]) ≠ 0 := by
      simpa only [map_natCast] using (map_ne_zero_iff _ algebraMap_padicInt_injective_of_dvr).mpr h0
    simpa only [map_natCast] using (map_ne_zero_iff _ G.algebraMap_injective).mpr h1
  have happrox_frac : ∀ n : ℕ, ∃ (k : ℕ) (z : G.Mbar → G.O'), ∀ f : G.Mbar,
      (etaLoc W v hvℓ g).val f -
        algebraMap G.O' (FractionRing G.O') (G.eig f ((u ^ k : E.Tsub) : E.Ttilde)) =
        algebraMap G.O' (FractionRing G.O') ((ℓ : G.O') ^ n * z f) := by
    intro n
    choose d1 M1 hd1 hM1 using fun f : G.Mbar ↦
      exists_denom_mat_fin_two ((TotalFrac.evalGL f (W.Q * W.M_loc v hvℓ) :
        GL (Fin 2) (FractionRing G.O')) : Matrix (Fin 2) (Fin 2) (FractionRing G.O'))
    choose d2 M2 hd2 hM2 using fun f : G.Mbar ↦
      exists_denom_mat_fin_two ((((TotalFrac.evalGL f (W.Q * W.M_loc v hvℓ))⁻¹ :
        GL (Fin 2) (FractionRing G.O')) : Matrix (Fin 2) (Fin 2) (FractionRing G.O')))
    let d : G.Mbar → G.O' := fun f ↦ d1 f * d2 f
    let M' : G.Mbar → Matrix (Fin 2) (Fin 2) G.O' := fun f ↦ d2 f • M1 f
    let M'' : G.Mbar → Matrix (Fin 2) (Fin 2) G.O' := fun f ↦ d1 f • M2 f
    have hd (f : G.Mbar) : d f ≠ 0 := mul_ne_zero (hd1 f) (hd2 f)
    have hM' (f : G.Mbar) : algebraMap G.O' (FractionRing G.O') (d f) •
        (TotalFrac.evalGL f (W.Q * W.M_loc v hvℓ) : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) =
        (M' f).map (algebraMap G.O' (FractionRing G.O')) := by
      rw [show d f = d1 f * d2 f from rfl, map_mul, mul_comm (algebraMap _ _ (d1 f)), ← smul_smul,
        hM1 f]
      ext i j; simp [M', smul_eq_mul]
    have hM'' (f : G.Mbar) : algebraMap G.O' (FractionRing G.O') (d f) •
        (((TotalFrac.evalGL f (W.Q * W.M_loc v hvℓ))⁻¹ : GL (Fin 2) (FractionRing G.O')) :
          Matrix (Fin 2) (Fin 2) (FractionRing G.O')) =
        (M'' f).map (algebraMap G.O' (FractionRing G.O')) := by
      rw [show d f = d1 f * d2 f from rfl, map_mul, ← smul_smul, hM2 f]
      ext i j; simp [M'', smul_eq_mul]
    choose K hK using fun f : G.Mbar ↦
      exists_maxIdeal_pow_le_span (mul_ne_zero (pow_ne_zero 2 (hd f)) (pow_ne_zero n hℓ_ne))
    let U : Set (New.decompGroup Gal(New.Ω/F) (New.placeOver v)) :=
      ⋂ f : G.Mbar, (fun h : New.decompGroup Gal(New.Ω/F) (New.placeOver v) ↦ g.1 * h.1⁻¹) ⁻¹'
        {x : Gal(New.Ω/F) | ∀ i j : Fin 2,
          (G.ρ f x : Matrix (Fin 2) (Fin 2) G.O') i j -
            (1 : Matrix (Fin 2) (Fin 2) G.O') i j ∈ IsLocalRing.maximalIdeal G.O' ^ (K f)}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun f ↦
      (G.continuous f (K f)).preimage (continuous_const.mul continuous_subtypeVal.inv)
    have hg_mem : g ∈ U := Set.mem_iInter.mpr fun f i j ↦ by simp [mul_inv_cancel, map_one]
    obtain ⟨p, hp⟩ := h_dense.exists_mem_open hU_open ⟨g, hg_mem⟩
    let h := σ' ^ p.1 * (p.2 : New.decompGroup Gal(New.Ω/F) (New.placeOver v))
    have h_entry (f : G.Mbar) (i j : Fin 2) :
        ∃ e : G.O', (G.ρ f (g.1 * h.1⁻¹) : Matrix (Fin 2) (Fin 2) G.O') i j -
          (1 : Matrix (Fin 2) (Fin 2) G.O') i j = (d f ^ 2 * (ℓ : G.O') ^ n) * e :=
      Ideal.mem_span_singleton.mp (hK f (Set.mem_iInter.mp hp f i j))
    choose E_mat hE_mat using fun f i j ↦ h_entry f i j
    refine ⟨p.1, fun f ↦ (M'' f * Matrix.of (E_mat f) *
        (G.ρ f h.1 : Matrix (Fin 2) (Fin 2) G.O') * M' f) 1 1, fun f ↦ ?_⟩
    have heta_at (x : New.decompGroup Gal(New.Ω/F) (New.placeOver v)) :
        (etaLoc W v hvℓ x).val f =
          conjByGL (TotalFrac.evalGL f (W.Q * W.M_loc v hvℓ)) (repMatrixK (G.ρ f) x.1) 1 1 :=
      localConj_evalHom W v hvℓ x f 1 1
    have heta_h : algebraMap G.O' (FractionRing G.O') (G.eig f ((u ^ p.1 : E.Tsub) : E.Ttilde)) =
        conjByGL (TotalFrac.evalGL f (W.Q * W.M_loc v hvℓ)) (repMatrixK (G.ρ f) h.1) 1 1 := by
      rw [← heta_at h]; exact (congrArg (fun z : TotalFrac G ↦ z.val f) (h_eta_dense p.1 p.2)).symm
    rw [heta_at g, heta_h]
    let Mf := TotalFrac.evalGL f (W.Q * W.M_loc v hvℓ)
    have hRdiff : repMatrixK (G.ρ f) g.1 - repMatrixK (G.ρ f) h.1 =
        ((algebraMap G.O' (FractionRing G.O') (d f ^ 2 * (ℓ : G.O') ^ n)) •
          (Matrix.of (E_mat f)).map (algebraMap G.O' (FractionRing G.O'))) *
          repMatrixK (G.ρ f) h.1 := by
      have hmulR : repMatrixK (G.ρ f) g.1 =
          repMatrixK (G.ρ f) (g.1 * h.1⁻¹) * repMatrixK (G.ρ f) h.1 := by
        conv_lhs => rw [show g.1 = (g.1 * h.1⁻¹) * h.1 by simp]
        simp only [repMatrixK, map_mul, Units.val_mul, Matrix.map_mul]
      rw [hmulR]; nth_rw 2 [← Matrix.one_mul (repMatrixK (G.ρ f) h.1)]; rw [← Matrix.sub_mul]
      congr 1; ext i j
      simp only [repMatrixK, Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      have hij := congrArg (algebraMap G.O' (FractionRing G.O')) (hE_mat f i j)
      simpa only [map_sub, Matrix.sub_apply, Matrix.one_apply, apply_ite, map_one, map_zero,
        map_mul] using hij
    have hmat : conjByGL Mf (repMatrixK (G.ρ f) g.1) - conjByGL Mf (repMatrixK (G.ρ f) h.1) =
        (algebraMap G.O' (FractionRing G.O') ((ℓ : G.O') ^ n)) •
          (M'' f * Matrix.of (E_mat f) * (G.ρ f h.1 : Matrix (Fin 2) (Fin 2) G.O') *
            M' f).map (algebraMap G.O' (FractionRing G.O')) := by
      simp only [conjByGL, ← Matrix.mul_sub, ← Matrix.sub_mul, hRdiff]
      dsimp only [Mf, repMatrixK]
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ← hM' f, ← hM'' f]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      congr 1
      simp only [map_mul, map_pow]; ring
    have h11 := congrFun (congrFun hmat 1) 1
    simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      ← map_mul] using h11
  obtain ⟨k₀, z₀, hz₀⟩ := happrox_frac 0
  let x : G.Mbar → G.O' := fun f ↦ G.eig f ((u ^ k₀ : E.Tsub) : E.Ttilde) + z₀ f
  have hx_eq (f : G.Mbar) : algebraMap G.O' (FractionRing G.O') (x f) = (etaLoc W v hvℓ g).val f := by
    have h := hz₀ f; simp only [pow_zero, one_mul] at h
    dsimp [x]; rw [map_add]; linear_combination -h
  have hx_dvd (n : ℕ) : ∃ k : ℕ, ∀ f : G.Mbar,
      (ℓ : G.O') ^ n ∣ x f - G.eig f ((u ^ k : E.Tsub) : E.Ttilde) := by
    obtain ⟨k, z, hz⟩ := happrox_frac n
    refine ⟨k, fun f ↦ ⟨z f, IsFractionRing.injective G.O' (FractionRing G.O') ?_⟩⟩
    rw [map_sub, hx_eq f, hz f]
  obtain ⟨t, ht⟩ := mem_Tsub_of_congr_seq G x fun n ↦ by
    obtain ⟨k, hk⟩ := hx_dvd n; exact ⟨u ^ k, hk⟩
  refine ⟨t, ?_, ?_⟩
  · ext f; change algebraMap G.O' (FractionRing G.O') (G.eig f (t : E.Ttilde)) = _; rw [ht f, hx_eq f]
  · obtain ⟨M, hM⟩ := exists_pow_ell_mem_I_sub (E := E) hG'_coprime hG'_index
    obtain ⟨N, hN⟩ := Tsub_dvd_pow_of_eig_dvd G
    obtain ⟨k, hk⟩ := hx_dvd (N + M)
    have hdvd : (ℓ : E.Tsub) ^ M ∣ t - u ^ k := hN M (t - u ^ k) fun f ↦ by
      simpa only [Subalgebra.coe_sub, map_sub, ht f] using hk f
    have htuk : t - u ^ k ∈ I_sub E := by
      obtain ⟨q, hq⟩ := hdvd; rw [hq]; exact (I_sub E).mul_mem_right q hM
    rw [show t - 1 = (t - u ^ k) + (u ^ k - 1) by ring]
    exact (I_sub E).add_mem htuk (hu_pow_mem k)

end LocalAtP

end Lib.BrumerStark.Ribet
