module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP25
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP34
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP35
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma twSplit_Zγ_diag {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    {lam₁ lam₂ : New.LocField (w.below F)} (hne : lam₁ ≠ lam₂)
    (hδ : δ.1 = Matrix.diagonal ![lam₁, lam₂])
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (z : GL (Fin 2) (New.LocField w)) (hz : z ∈ twistedCentralizer w hwσ γ) :
    let ι : New.LocField (w.below F) →+* New.LocField w :=
      New.locMap (algebraMap F (quadExtField F d)) rfl
    ∃ d₀ d₁ : (New.LocField (w.below F))ˣ, z.1 = Matrix.diagonal ![ι d₀.1, ι d₁.1] := by
  intro ι
  have hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)) := by
    have htr : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace = lam₁ + lam₂ := by
      rw [hδ]; simp
    have hdt : (δ.det : New.LocField (w.below F)) = lam₁ * lam₂ := by
      change δ.1.det = _; rw [hδ, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
    rw [htr, hdt]
    intro h
    exact hne (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination h)))
  rw [Z_γ_eq_map_Z_δ hd hσ w hwσ hram hd8 γ δ hreg hnorm] at hz
  rcases hz with ⟨z₀, hz₀, rfl⟩
  obtain ⟨hz01, hz10⟩ := (mem_centralizer_diag_iff hne hδ z₀).mp hz₀
  have hz00_ne : z₀.1 0 0 ≠ 0 := fun h0 ↦ z₀.det.ne_zero (by
    change z₀.1.det = 0; rw [Matrix.det_fin_two, h0, hz10]; ring)
  have hz11_ne : z₀.1 1 1 ≠ 0 := fun h0 ↦ z₀.det.ne_zero (by
    change z₀.1.det = 0; rw [Matrix.det_fin_two, h0, hz01]; ring)
  refine ⟨Units.mk0 (z₀.1 0 0) hz00_ne, Units.mk0 (z₀.1 1 1) hz11_ne, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ι, Matrix.GeneralLinearGroup.map, hz01, hz10]

lemma twSplit_Mγ_eq {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    {lam₁ lam₂ : New.LocField (w.below F)} (hne : lam₁ ≠ lam₂)
    (hδ : δ.1 = Matrix.diagonal ![lam₁, lam₂])
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ) :
    maxCompactSubgroup (twistedCentralizer w hwσ γ) =
      twistedCentralizer w hwσ γ ⊓ New.localIntGL (Fin 2) w := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map σ
  let K_w := New.localIntGL (Fin 2) w
  let Z_γ := twistedCentralizer w hwσ γ
  have hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠
      4 * (δ.det : New.LocField v) := by
    have htr : (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace = lam₁ + lam₂ := by
      rw [hδ]; simp
    have hdt : (δ.det : New.LocField v) = lam₁ * lam₂ := by
      change δ.1.det = _; rw [hδ, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
    rw [htr, hdt]; intro h
    exact hne (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination h)))
  have hZγ_eq := Z_γ_eq_map_Z_δ hd hσ w hwσ hram hd8 γ δ hreg hnorm
  have hι_diag : (ι_loc δ).1 = Matrix.diagonal ![ι lam₁, ι lam₂] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ι_loc, Matrix.GeneralLinearGroup.map, hδ]
  have hι_ne : ι lam₁ ≠ ι lam₂ := fun h ↦ hne (ι.injective h)
  have hZγ_le : Z_γ ≤ Subgroup.centralizer {ι_loc δ} := by
    dsimp only [Z_γ]; rw [hZγ_eq]
    rintro _ ⟨z₀, hz₀, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff] at hz₀
    rw [Subgroup.mem_centralizer_iff]
    intro g hg; rw [Set.mem_singleton_iff] at hg; subst hg
    rw [← map_mul, ← map_mul, hz₀ δ rfl]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun U hUZ ↦ iSup_le fun hUc ↦ fun g hgU ↦ ⟨hUZ hgU, ?_⟩
    have hU_le : U ≤ maxCompactSubgroup (Subgroup.centralizer {ι_loc δ}) :=
      le_iSup_of_le U (le_iSup_of_le (hUZ.trans hZγ_le) (le_iSup_of_le hUc le_rfl))
    rw [maxCompactSubgroup_diag_eq w hι_ne hι_diag] at hU_le
    exact (hU_le hgU).2
  · have hKc : IsCompact (Z_γ ⊓ K_w : Set (GL (Fin 2) (New.LocField w))) := by
      have hZcl : IsClosed (Z_γ : Set (GL (Fin 2) (New.LocField w))) := by
        have heq : (Z_γ : Set (GL (Fin 2) (New.LocField w))) =
            ⋂ i : Fin 2, ⋂ j : Fin 2,
              (fun g : GL (Fin 2) (New.LocField w) ↦
                ((g.1 * γ.1) i j, (γ.1 * (g.1.map σ)) i j)) ⁻¹'
                Set.diagonal (New.LocField w) := by
          ext g
          simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_diagonal_iff]
          change g * γ * (σ_loc g)⁻¹ = γ ↔
            ∀ i j : Fin 2, (g.1 * γ.1) i j = (γ.1 * (g.1.map σ)) i j
          rw [mul_inv_eq_iff_eq_mul, Units.ext_iff, Matrix.ext_iff]
          rfl
        rw [heq]
        refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_diagonal.preimage (Continuous.prodMk ?_ ?_)
        · simp only [Matrix.mul_apply, Fin.sum_univ_two]
          have h1 : Continuous fun g : GL (Fin 2) (New.LocField w) ↦ g.1 i 0 := by fun_prop
          have h2 : Continuous fun g : GL (Fin 2) (New.LocField w) ↦ g.1 i 1 := by fun_prop
          fun_prop
        · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
          have hσc : Continuous σ := New.continuous_locMap _ hwσ
          have h1 : Continuous fun g : GL (Fin 2) (New.LocField w) ↦ g.1 0 j := by fun_prop
          have h2 : Continuous fun g : GL (Fin 2) (New.LocField w) ↦ g.1 1 j := by fun_prop
          fun_prop
      have hset : (Z_γ ⊓ K_w : Set (GL (Fin 2) (New.LocField w))) =
          (K_w : Set (GL (Fin 2) (New.LocField w))) ∩ (Z_γ : Set (GL (Fin 2) (New.LocField w))) := by
        ext x; simp [and_comm]
      rw [hset]
      exact (New.isCompact_localIntGL w).inter_right hZcl
    exact le_iSup_of_le (Z_γ ⊓ K_w) (le_iSup_of_le inf_le_left (le_iSup_of_le hKc le_rfl))

lemma twSplit_Mγ_diag {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    {lam₁ lam₂ : New.LocField (w.below F)} (hne : lam₁ ≠ lam₂)
    (hδ : δ.1 = Matrix.diagonal ![lam₁, lam₂])
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (m : ↥(twistedCentralizer w hwσ γ ⊓ New.localIntGL (Fin 2) w)) :
    let ι : New.LocField (w.below F) →+* New.LocField w :=
      New.locMap (algebraMap F (quadExtField F d)) rfl
    ∃ d₀ d₁ : (New.LocField (w.below F))ˣ,
      m.1.1 = Matrix.diagonal ![ι d₀.1, ι d₁.1] ∧
      Valued.v d₀.1 = 1 ∧ Valued.v d₁.1 = 1 := by
  intro ι
  obtain ⟨d₀, d₁, hm⟩ := twSplit_Zγ_diag hd hd8 hσ w hwσ hram γ δ hne hδ hnorm m.1 m.2.1
  have hmk := (mem_localIntGL_iff_det w m.1).mp m.2.2
  have h00_w : Valued.v (ι d₀.1) ≤ 1 := by
    have h0 := hmk.1 0 0; change Valued.v (m.1.1 0 0) ≤ 1 at h0; rw [hm] at h0; exact h0
  have h11_w : Valued.v (ι d₁.1) ≤ 1 := by
    have h1 := hmk.1 1 1; change Valued.v (m.1.1 1 1) ≤ 1 at h1; rw [hm] at h1; exact h1
  have hdet_w : Valued.v (ι d₀.1 * ι d₁.1) = 1 := by
    have := hmk.2; change Valued.v m.1.1.det = 1 at this
    rwa [hm, Matrix.det_diagonal, Fin.prod_univ_two] at this
  have hd₀_w : Valued.v (ι d₀.1) = 1 := le_antisymm h00_w (by
    by_contra! hlt
    rw [map_mul] at hdet_w
    exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt h11_w zero_le zero_lt_one).ne hdet_w)
  have hd₁_w : Valued.v (ι d₁.1) = 1 := le_antisymm h11_w (by
    by_contra! hlt
    rw [map_mul] at hdet_w
    have hbad : Valued.v (ι d₀.1) * Valued.v (ι d₁.1) < 1 := by
      calc Valued.v (ι d₀.1) * Valued.v (ι d₁.1) ≤ 1 * Valued.v (ι d₁.1) :=
            mul_le_mul_of_nonneg_right h00_w zero_le
        _ < 1 * 1 := mul_lt_mul_of_pos_left hlt zero_lt_one
        _ = 1 := mul_one 1
    exact hbad.ne hdet_w)
  have hd₀_v : Valued.v d₀.1 = 1 := by
    rw [v_locMap_ram_eq_sq w hram] at hd₀_w
    exact le_antisymm (by
      by_contra! hgt
      exact not_lt_of_ge hd₀_w.le (by rw [pow_two]; simpa using mul_lt_mul'' hgt hgt)) (by
      by_contra! hlt
      exact not_lt_of_ge hd₀_w.symm.le (by
        rw [pow_two]; exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt hlt.le zero_le zero_lt_one))
  have hd₁_v : Valued.v d₁.1 = 1 := by
    rw [v_locMap_ram_eq_sq w hram] at hd₁_w
    exact le_antisymm (by
      by_contra! hgt
      exact not_lt_of_ge hd₁_w.le (by rw [pow_two]; simpa using mul_lt_mul'' hgt hgt)) (by
      by_contra! hlt
      exact not_lt_of_ge hd₁_w.symm.le (by
        rw [pow_two]; exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt hlt.le zero_le zero_lt_one))
  exact ⟨d₀, d₁, hm, hd₀_v, hd₁_v⟩

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
