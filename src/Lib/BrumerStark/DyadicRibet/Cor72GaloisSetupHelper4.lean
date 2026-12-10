module

public import Lib.BrumerStark.DyadicRibet.Cor72GaloisSetupHelper1
import Lib.BrumerStark.DyadicRibet.Cor72GaloisSetupHelper2
import Lib.BrumerStark.DyadicRibet.Cor72GaloisSetupHelper3
import Mathlib.Topology.Connected.Separation

/-!
# Helper part 4 for `Cor72GaloisSetup`
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra Matrix IsMulCommutative

namespace Lib.BrumerStark.DyadicRibet

namespace Cor72GaloisSetupHelper

section HypothesisVerification

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DyadicData F H} {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)}

/-- Local lower-triangularity with `ξ_v ≡ ψ (mod I)` at every `v ∈ D.S` (`BS2` Lemma 6.4(1), L531). -/
theorem dyadicGalois_local_triangular (E : DyadicCongruenceDatum F H D Θ_sharp)
    [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω] (G : DyadicGaloisRepDatum E) :
    ∃ (M : DyadicPlaceIdx D → GL (Fin 2) (FractionRing E.Hecke))
      (η ξ : ∀ v : DyadicPlaceIdx D, dyadicDecompGroup v →* E.Heckeˣ),
      (∀ (v : DyadicPlaceIdx D) (σ : dyadicDecompGroup v),
        (((M v)⁻¹ * G.ρ σ * M v : GL (Fin 2) (FractionRing E.Hecke)) :
            Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 0 0 =
          algebraMap E.Hecke (FractionRing E.Hecke) ((η v σ : E.Heckeˣ) : E.Hecke) ∧
        (((M v)⁻¹ * G.ρ σ * M v : GL (Fin 2) (FractionRing E.Hecke)) :
            Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 0 1 = 0 ∧
        (((M v)⁻¹ * G.ρ σ * M v : GL (Fin 2) (FractionRing E.Hecke)) :
            Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 1 1 =
          algebraMap E.Hecke (FractionRing E.Hecke) ((ξ v σ : E.Heckeˣ) : E.Hecke)) ∧
      (∀ (v : DyadicPlaceIdx D) (σ : dyadicDecompGroup v),
        ((ξ v σ : E.Heckeˣ) : E.Hecke) - ((dyadicTautChar E σ : E.Heckeˣ) : E.Hecke) ∈
          dyadicEisensteinIdeal E) := by
  have hinj : Function.Injective (algebraMap E.Hecke (FractionRing E.Hecke)) :=
    IsFractionRing.injective E.Hecke (FractionRing E.Hecke)
  obtain ⟨M₀, hM₀⟩ := exists_two_pow_mem_dyadicEisensteinIdeal E
  have htr_all := (dyadicGalois_trace_det_congr E G).1
  have hv_data (v : DyadicPlaceIdx D) :
      ∃ Mv : GL (Fin 2) (FractionRing E.Hecke),
        (∀ σ : dyadicDecompGroup v,
          (((Mv⁻¹ * G.ρ σ * Mv : GL (Fin 2) (FractionRing E.Hecke)) :
              Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 0 1 = 0) ∧
          ∃ a : E.Hecke,
            ((Mv⁻¹ * G.ρ σ * Mv : GL (Fin 2) (FractionRing E.Hecke)) :
                Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 0 0 =
              algebraMap E.Hecke (FractionRing E.Hecke) a ∧
            a - 1 ∈ dyadicEisensteinIdeal E) := by
    let A := dyadicChosenPlace v
    have hA : New.IsPlaceOver A v.1 := dyadicChosenPlace_isPlaceOver v
    obtain ⟨Mv, hord⟩ := G.ordinary v.1 v.2 A hA
    refine ⟨Mv, fun σ ↦ ⟨(hord σ.1 σ.2).1, ?_⟩⟩
    obtain ⟨N, hlat, hextra⟩ := exists_two_pow_clear_lattice E G
      ![((Mv : GL (Fin 2) (FractionRing E.Hecke)) : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)),
        ((Mv⁻¹ : GL (Fin 2) (FractionRing E.Hecke)) : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke))]
    obtain ⟨Z_M, hZ_M⟩ := hextra 0
    obtain ⟨Z_Minv, hZ_Minv⟩ := hextra 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hZ_M hZ_Minv
    obtain ⟨φ, hφ⟩ := hA.exists_isFrob Gal(New.Ω/F)
    let U₀ : Set Gal(New.Ω/F) :=
      {x | ∃ y ∈ G.lattice, (G.ρ x : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) - 1 =
        (2 : E.Hecke) ^ (4 * N + M₀) • y}
    have h1_mem : (1 : Gal(New.Ω/F)) ∈ U₀ := ⟨0, G.lattice.zero_mem, by simp⟩
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (G.continuous (4 * N + M₀)) h1_mem
    let I_A := New.inertiaGroup Gal(New.Ω/F) A
    let K_set : Subgroup Gal(New.Ω/F) :=
      { carrier := {g | ∃ (k : ℤ) (i : Gal(New.Ω/F)), i ∈ I_A ∧
          ∃ w ∈ V.toSubgroup, g = φ ^ k * i * w}
        one_mem' := ⟨0, 1, I_A.one_mem, 1, V.toSubgroup.one_mem, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨k₁, i₁, hi₁, w₁, hw₁, rfl⟩ ⟨k₂, i₂, hi₂, w₂, hw₂, rfl⟩
          have hw' : (φ ^ k₂ * i₂)⁻¹ * w₁ * (φ ^ k₂ * i₂) ∈ V.toSubgroup :=
            (inferInstance : V.toSubgroup.Normal).conj_mem _ hw₁ _
          have hi' : φ ^ (-k₂) * i₁ * φ ^ k₂ ∈ I_A := by
            simpa [zpow_neg] using New.conj_mem_inertiaGroup_of_mem_decompGroup
              (Subgroup.zpow_mem _ hφ.mem_decompGroup (-k₂)) hi₁
          refine ⟨k₁ + k₂, φ ^ (-k₂) * i₁ * φ ^ k₂ * i₂, I_A.mul_mem hi' hi₂,
            (φ ^ k₂ * i₂)⁻¹ * w₁ * (φ ^ k₂ * i₂) * w₂, V.toSubgroup.mul_mem hw' hw₂, ?_⟩
          rw [zpow_add]
          group
        inv_mem' := by
          rintro _ ⟨k, i, hi, w, hw, rfl⟩
          have hi' : φ ^ k * i⁻¹ * φ ^ (-k) ∈ I_A := by
            simpa [zpow_neg] using New.conj_mem_inertiaGroup_of_mem_decompGroup
              (Subgroup.zpow_mem _ hφ.mem_decompGroup k) (I_A.inv_mem hi)
          have hw' : (φ ^ (-k) * (φ ^ k * i⁻¹ * φ ^ (-k)))⁻¹ * w⁻¹ *
              (φ ^ (-k) * (φ ^ k * i⁻¹ * φ ^ (-k))) ∈ V.toSubgroup :=
            (inferInstance : V.toSubgroup.Normal).conj_mem _ (V.toSubgroup.inv_mem hw) _
          refine ⟨-k, φ ^ k * i⁻¹ * φ ^ (-k), hi', _, hw', ?_⟩
          group }
    have hK_open : K_set.IsOpen := Subgroup.isOpen_mono
      (fun w hw ↦ ⟨0, 1, I_A.one_mem, w, hw, by simp⟩) V.isOpen'
    have hI_le : I_A ≤ K_set := fun i hi ↦ ⟨0, i, hi, 1, V.toSubgroup.one_mem, by simp⟩
    have hφ_mem : φ ∈ K_set := ⟨1, 1, I_A.one_mem, 1, V.toSubgroup.one_mem, by simp⟩
    obtain ⟨k, i, hi, w, hw, hσ_eq⟩ := hA.decompGroup_le hφ hK_open hI_le hφ_mem σ.2
    let h : dyadicDecompGroup v := ⟨φ ^ k * i, Subgroup.mul_mem _
      (Subgroup.zpow_mem _ hφ.mem_decompGroup k) hi.mem_decompGroup⟩
    have hdiff_mem : σ.1 * h.1⁻¹ ∈ V.toSubgroup := by
      have : σ.1 * h.1⁻¹ = (φ ^ k * i) * w * (φ ^ k * i)⁻¹ := by dsimp [h]; rw [hσ_eq]
      rw [this]
      exact (inferInstance : V.toSubgroup.Normal).conj_mem _ hw _
    obtain ⟨y, hy_lat, hy_eq⟩ := hV hdiff_mem
    obtain ⟨Zy, hZy⟩ := hlat y hy_lat
    obtain ⟨Zh, hZh⟩ := hlat _ (G.ρ_mem_lattice h.1)
    let C : dyadicDecompGroup v →* GL (Fin 2) (FractionRing E.Hecke) :=
      { toFun := fun x ↦ Mv⁻¹ * G.ρ x.1 * Mv
        map_one' := by simp
        map_mul' := fun x₁ x₂ ↦ by simp [mul_assoc] }
    have hC01 (x : dyadicDecompGroup v) :
        ((C x : GL (Fin 2) (FractionRing E.Hecke)) :
          Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 0 1 = 0 :=
      (hord x.1 x.2).1
    have hC00_mul (x₁ x₂ : dyadicDecompGroup v) :
        ((C (x₁ * x₂) : GL (Fin 2) (FractionRing E.Hecke)) :
          Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 0 0 =
        ((C x₁ : GL (Fin 2) (FractionRing E.Hecke)) :
          Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 0 0 *
        ((C x₂ : GL (Fin 2) (FractionRing E.Hecke)) :
          Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 0 0 := by
      rw [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hC01 x₁, zero_mul, add_zero]
    have hU_unit : IsUnit (E.U v.1) := by
      have hImax : dyadicEisensteinIdeal E ≤ IsLocalRing.maximalIdeal E.Hecke :=
        IsLocalRing.le_maximalIdeal (dyadicEisensteinIdeal_ne_top E)
      have hsub : E.U v.1 - 1 ∈ dyadicEisensteinIdeal E := by
        change E.φ (E.U v.1 - 1) = 0
        simp only [map_sub, map_one, E.φ_U v.1 v.2, sub_self]
      exact IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦
        IsLocalRing.notMem_maximalIdeal.mpr isUnit_one (by
          have h1mem : (1 : E.Hecke) ∈ IsLocalRing.maximalIdeal E.Hecke := by
            convert (IsLocalRing.maximalIdeal E.Hecke).sub_mem hmem (hImax hsub) using 1
            ring
          exact h1mem)
    let uU : E.Heckeˣ := hU_unit.unit
    have hC_h : ((C h : GL (Fin 2) (FractionRing E.Hecke)) :
          Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 0 0 =
        algebraMap E.Hecke (FractionRing E.Hecke) ((uU ^ k : E.Heckeˣ) : E.Hecke) := by
      let φ' : dyadicDecompGroup v := ⟨φ, hφ.mem_decompGroup⟩
      let i' : dyadicDecompGroup v := ⟨i, hi.mem_decompGroup⟩
      have hC_i : ((C i' : GL (Fin 2) (FractionRing E.Hecke)) :
          Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 0 0 = 1 :=
        (hord i i'.2).2.1 hi
      have hC_φ : ((C φ' : GL (Fin 2) (FractionRing E.Hecke)) :
          Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 0 0 =
          algebraMap E.Hecke (FractionRing E.Hecke) (uU : E.Hecke) :=
        (hord φ φ'.2).2.2 hφ
      have hC_inv (x : dyadicDecompGroup v) (a : E.Heckeˣ)
          (hx : ((C x : GL (Fin 2) (FractionRing E.Hecke)) :
            Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 0 0 =
            algebraMap E.Hecke (FractionRing E.Hecke) (a : E.Hecke)) :
          ((C x⁻¹ : GL (Fin 2) (FractionRing E.Hecke)) :
            Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 0 0 =
          algebraMap E.Hecke (FractionRing E.Hecke) ((a⁻¹ : E.Heckeˣ) : E.Hecke) := by
        have h1 : ((C (x * x⁻¹) : GL (Fin 2) (FractionRing E.Hecke)) :
            Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 0 0 = 1 := by simp [C]
        rw [hC00_mul, hx] at h1
        have h2 : algebraMap E.Hecke (FractionRing E.Hecke) (a : E.Hecke) *
            algebraMap E.Hecke (FractionRing E.Hecke) ((a⁻¹ : E.Heckeˣ) : E.Hecke) = 1 := by
          rw [← map_mul, Units.mul_inv, map_one]
        exact (a.isUnit.map (algebraMap E.Hecke (FractionRing E.Hecke))).mul_left_cancel
          (h1.trans h2.symm)
      have hC_pow (n : ℕ) : ((C (φ' ^ n) : GL (Fin 2) (FractionRing E.Hecke)) :
          Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 0 0 =
          algebraMap E.Hecke (FractionRing E.Hecke) ((uU ^ n : E.Heckeˣ) : E.Hecke) := by
        induction n with
        | zero => simp [C]
        | succ n ih =>
          rw [pow_succ, hC00_mul, ih, hC_φ, pow_succ, Units.val_mul, map_mul]
      have hC_zpow : ((C (φ' ^ k) : GL (Fin 2) (FractionRing E.Hecke)) :
          Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 0 0 =
          algebraMap E.Hecke (FractionRing E.Hecke) ((uU ^ k : E.Heckeˣ) : E.Hecke) := by
        cases k with
        | ofNat m => simpa using hC_pow m
        | negSucc m =>
          rw [zpow_negSucc]
          exact (hC_inv (φ' ^ (m + 1)) (uU ^ (m + 1)) (hC_pow (m + 1))).trans
            (by simp [zpow_negSucc])
      rw [show h = φ' ^ k * i' from by ext1; rfl, hC00_mul, hC_i, mul_one, hC_zpow]
    let Z : Matrix (Fin 2) (Fin 2) E.Hecke := Z_Minv * Zy * Zh * Z_M
    have hdiff : ((C σ : GL (Fin 2) (FractionRing E.Hecke)) :
          Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) -
        ((C h : GL (Fin 2) (FractionRing E.Hecke)) :
          Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) =
        (2 : E.Hecke) ^ M₀ • Z.map (algebraMap E.Hecke (FractionRing E.Hecke)) := by
      have hρ_diff : (G.ρ σ.1 : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) -
          (G.ρ h.1 : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) =
          ((G.ρ (σ.1 * h.1⁻¹) : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) - 1) *
            (G.ρ h.1 : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) := by
        rw [sub_mul, one_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel_right]
      have hCdiff : ((C σ : GL (Fin 2) (FractionRing E.Hecke)) :
            Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) -
          ((C h : GL (Fin 2) (FractionRing E.Hecke)) :
            Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) =
          (Mv⁻¹ : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) *
            ((G.ρ σ.1 : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) -
              (G.ρ h.1 : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke))) *
            (Mv : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) := by
        simp [C, mul_sub, sub_mul, Matrix.mul_assoc]
      rw [hCdiff, hρ_diff, hy_eq]
      dsimp [Z]
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ← hZ_Minv, ← hZy, ← hZh, ← hZ_M]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      congr 1
      · rw [show 4 * N + M₀ = M₀ + (N + (N + (N + N))) by omega]
        simp only [pow_add]
      · simp only [Matrix.coe_units_inv]
    have h00_diff := congrFun (congrFun hdiff 0) 0
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Algebra.smul_def,
      hC_h] at h00_diff
    refine ⟨((uU ^ k : E.Heckeˣ) : E.Hecke) + (2 : E.Hecke) ^ M₀ * Z 0 0, ?_, ?_⟩
    · rw [map_add, map_mul]; linear_combination h00_diff
    · have hUk : ((uU ^ k : E.Heckeˣ) : E.Hecke) - 1 ∈ dyadicEisensteinIdeal E := by
        change E.φ (((uU ^ k : E.Heckeˣ) : E.Hecke) - 1) = 0
        have hφu' : Units.map E.φ.toMonoidHom uU = 1 :=
          Units.ext (by change E.φ (E.U v.1) = 1; exact E.φ_U v.1 v.2)
        simp only [map_sub, map_one]
        rw [show E.φ ((uU ^ k : E.Heckeˣ) : E.Hecke) =
            ((Units.map E.φ.toMonoidHom (uU ^ k) : _) : _) from rfl,
          map_zpow, hφu', one_zpow, Units.val_one, sub_self]
      rw [show ((uU ^ k : E.Heckeˣ) : E.Hecke) + (2 : E.Hecke) ^ M₀ * Z 0 0 - 1 =
          (((uU ^ k : E.Heckeˣ) : E.Hecke) - 1) + (2 : E.Hecke) ^ M₀ * Z 0 0 by ring]
      exact Ideal.add_mem _ hUk (Ideal.mul_mem_right _ _ hM₀)
  choose M hM_spec using hv_data
  choose a ha_eq ha_mem using fun v (σ : dyadicDecompGroup v) ↦ (hM_spec v σ).2
  have ha_mul (v : DyadicPlaceIdx D) (σ₁ σ₂ : dyadicDecompGroup v) :
      a v (σ₁ * σ₂) = a v σ₁ * a v σ₂ := by
    apply hinj
    rw [map_mul, ← ha_eq, ← ha_eq, ← ha_eq]
    have h01 := (hM_spec v σ₁).1
    change (((M v)⁻¹ * G.ρ (σ₁ * σ₂).1 * M v : GL (Fin 2) (FractionRing E.Hecke)) :
      Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 0 0 = _
    rw [show (σ₁ * σ₂ : dyadicDecompGroup v).1 = σ₁.1 * σ₂.1 from rfl, map_mul,
      show (M v)⁻¹ * (G.ρ σ₁.1 * G.ρ σ₂.1) * M v =
        ((M v)⁻¹ * G.ρ σ₁.1 * M v) * ((M v)⁻¹ * G.ρ σ₂.1 * M v) by group,
      Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h01, zero_mul, add_zero]
  have ha_one (v : DyadicPlaceIdx D) : a v 1 = 1 := by
    apply hinj; rw [map_one, ← ha_eq]; simp
  let η : ∀ v : DyadicPlaceIdx D, dyadicDecompGroup v →* E.Heckeˣ := fun v ↦
    { toFun := fun σ ↦
        { val := a v σ
          inv := a v σ⁻¹
          val_inv := by rw [← ha_mul, mul_inv_cancel, ha_one]
          inv_val := by rw [← ha_mul, inv_mul_cancel, ha_one] }
      map_one' := Units.ext (ha_one v)
      map_mul' := fun σ₁ σ₂ ↦ Units.ext (ha_mul v σ₁ σ₂) }
  choose t ht_eq ht_mem using fun g ↦ htr_all g
  let b : ∀ v : DyadicPlaceIdx D, dyadicDecompGroup v → E.Hecke := fun v σ ↦ t σ.1 - a v σ
  have hb_eq (v : DyadicPlaceIdx D) (σ : dyadicDecompGroup v) :
      (((M v)⁻¹ * G.ρ σ * M v : GL (Fin 2) (FractionRing E.Hecke)) :
        Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) 1 1 =
        algebraMap E.Hecke (FractionRing E.Hecke) (b v σ) := by
    have htr : Matrix.trace (((M v)⁻¹ * G.ρ σ * M v : GL (Fin 2) (FractionRing E.Hecke)) :
        Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) =
        Matrix.trace (G.ρ σ.1 : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)) := by
      rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
    rw [Matrix.trace_fin_two] at htr
    simp only [b, map_sub]
    linear_combination htr - ht_eq σ.1 - ha_eq v σ
  have hb_mul (v : DyadicPlaceIdx D) (σ₁ σ₂ : dyadicDecompGroup v) :
      b v (σ₁ * σ₂) = b v σ₁ * b v σ₂ := by
    apply hinj
    rw [map_mul, ← hb_eq, ← hb_eq, ← hb_eq]
    have h01 := (hM_spec v σ₂).1
    rw [show (σ₁ * σ₂ : dyadicDecompGroup v).1 = σ₁.1 * σ₂.1 from rfl, map_mul,
      show (M v)⁻¹ * (G.ρ σ₁.1 * G.ρ σ₂.1) * M v =
        ((M v)⁻¹ * G.ρ σ₁.1 * M v) * ((M v)⁻¹ * G.ρ σ₂.1 * M v) by group,
      Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h01, mul_zero, zero_add]
  have hb_one (v : DyadicPlaceIdx D) : b v 1 = 1 := by
    apply hinj; rw [map_one, ← hb_eq]; simp
  let ξ : ∀ v : DyadicPlaceIdx D, dyadicDecompGroup v →* E.Heckeˣ := fun v ↦
    { toFun := fun σ ↦
        { val := b v σ
          inv := b v σ⁻¹
          val_inv := by rw [← hb_mul, mul_inv_cancel, hb_one]
          inv_val := by rw [← hb_mul, inv_mul_cancel, hb_one] }
      map_one' := Units.ext (hb_one v)
      map_mul' := fun σ₁ σ₂ ↦ Units.ext (hb_mul v σ₁ σ₂) }
  refine ⟨M, η, ξ, fun v σ ↦ ⟨ha_eq v σ, (hM_spec v σ).1, hb_eq v σ⟩, fun v σ ↦ ?_⟩
  change b v σ - ((dyadicTautChar E σ.1 : E.Heckeˣ) : E.Hecke) ∈ dyadicEisensteinIdeal E
  rw [show b v σ - ((dyadicTautChar E σ.1 : E.Heckeˣ) : E.Hecke) =
      (t σ.1 - (((dyadicCycChar E σ.1 : E.Heckeˣ) : E.Hecke) +
        ((dyadicTautChar E σ.1 : E.Heckeˣ) : E.Hecke))) +
      (((dyadicCycChar E σ.1 : E.Heckeˣ) : E.Hecke) - 1) - (a v σ - 1) by
    dsimp [b]; ring]
  exact Ideal.sub_mem _ (Ideal.add_mem _ (ht_mem σ.1) (dyadicCycChar_sub_one_mem E σ.1))
    (ha_mem v σ)

/-- `span_𝕋 ρ(Gal(Ω/F))` is a finitely generated `𝕋`-module (submodule of `G.lattice`). -/
theorem dyadicGalois_span_finite (E : DyadicCongruenceDatum F H D Θ_sharp)
    [Algebra F New.Ω] (G : DyadicGaloisRepDatum E) :
    Module.Finite E.Hecke (Submodule.span E.Hecke (Set.range fun g : Gal(New.Ω/F) ↦
      (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke)))) := by
  have : IsNoetherianRing E.Hecke := dyadicHecke_isNoetherian E
  have : Module.Finite E.Hecke G.lattice := Module.Finite.iff_fg.mpr G.lattice_fg
  have hle : Submodule.span E.Hecke (Set.range fun g : Gal(New.Ω/F) ↦
      (G.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing E.Hecke))) ≤ G.lattice :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr G.ρ_mem_lattice)
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

end HypothesisVerification

end Cor72GaloisSetupHelper

end Lib.BrumerStark.DyadicRibet
