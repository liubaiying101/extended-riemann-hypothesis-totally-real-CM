module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP09
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP45
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP46
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP47
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP48
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP54Aux2
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP54Aux3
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

lemma elliptic_w_sum_eq {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k d_Δ : ℕ) {t Δ : New.LocField (w.below F)}
    (hΔ_ns : ¬ IsSquare Δ) (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (δ₀ : GL (Fin 2) (New.LocField (w.below F))) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (γ_eff : GL (Fin 2) (New.LocField w))
    (hnorm_eff : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ₀ =
      γ_eff * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ_eff)
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (hπσ : New.locMap (quadExtGalAut F d).toRingHom hwσ (π : New.LocField w) = -(π : New.LocField w))
    (Pw : GL (Fin 2) (New.LocField w)) (L_max : ℕ)
    (valid : Fin (L_max + 1) → New.LocField w → Prop)
    (hvalid_ball : ∀ (ℓ : ℤ) (z : New.LocField w),
      matBallFn w k ((Pw * glUpperBot w (π ^ ℓ) 1 z)⁻¹ * γ_eff *
        Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
          (Pw * glUpperBot w (π ^ ℓ) 1 z)) = 1 →
      ∃ ℓ_fin : Fin (L_max + 1), ℓ = (ℓ_fin.val : ℤ) ∧ Valued.v z ≤ 1 ∧ valid ℓ_fin z)
    (hvalid_cong : ∀ (ℓ_fin : Fin (L_max + 1)) (z₁ z₂ : New.LocField w),
      Valued.v z₁ ≤ 1 → Valued.v z₂ ≤ 1 → Valued.v (z₁ - z₂) ≤ WithZero.exp (-(ℓ_fin.val : ℤ)) →
      (valid ℓ_fin z₁ ↔ valid ℓ_fin z₂))
    (hball_valid : ∀ (ℓ_fin : Fin (L_max + 1)) (z : New.LocField w),
      Valued.v z ≤ 1 → valid ℓ_fin z →
      matBallFn w k ((Pw * glUpperBot w (π ^ (ℓ_fin.val : ℤ)) 1 z)⁻¹ * γ_eff *
        Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
          (Pw * glUpperBot w (π ^ (ℓ_fin.val : ℤ)) 1 z)) = 1) :
    let _v := w.below F
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let Z_γ := twistedCentralizer w hwσ γ_eff
    let c_Δ : ℕ := if Even d_Δ then 1 else 2
    let B₀_w := locIntBallSubgroup w 0
    (c_Δ : ℂ) * (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      matBallFn w k (q.out⁻¹ * γ_eff * σ_loc q.out)) =
    2 * ∑ ℓ : Fin (L_max + 1),
      (Nat.card {z : B₀_w ⧸ (locIntBallSubgroup w (ℓ.val : ℤ)).addSubgroupOf B₀_w //
        valid ℓ z.out.1} : ℂ) := by
  intro v σ_loc K_w Z_γ c_Δ B₀_w
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  let K_v := New.localIntGL (Fin 2) v
  let Z_δ := Subgroup.centralizer {δ₀}
  have h2v : Valued.v (2 : New.LocField v) = 1 := v_two_eq_one_of_ram hd8 w hram
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_ns ⟨0, by simp [h0]⟩
  have hreg₀ : δ₀.1.trace ^ 2 ≠ 4 * δ₀.1.det := by
    rw [hδ₀, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    intro h0
    exact hΔ_ne ((mul_eq_zero.mp (by linear_combination h0 : 4 * Δ = 0)).resolve_left (by norm_num))
  obtain ⟨hM₀_iff, _, hmax_γ, hZ_comm⟩ :=
    elliptic_maxCompactSubgroup_eq hσ w hwσ hram hd8 hd hΔ_ns hΔ_v δ₀ hδ₀ γ_eff hnorm_eff
  obtain ⟨hPi_Z, hPi_sq, hPi_det, hZ_dec⟩ := elliptic_Z_δ_decomp v h2v hΔ_ns hΔ_v δ₀ hδ₀
  let T_r := glDiagUnit v ((New.uniformizer v) ^ (d_Δ / 2)) 1
  let M₀ : Subgroup (GL (Fin 2) (New.LocField v)) := Z_δ ⊓ K_v.map (MulAut.conj T_r).toMonoidHom
  let M_γ : Subgroup (GL (Fin 2) (New.LocField w)) := M₀.map ι_loc
  let Pi_δ : GL (Fin 2) (New.LocField v) := Matrix.GeneralLinearGroup.mk'' !![0, Δ; 1, 0]
    (by rw [Matrix.det_fin_two_of]; simp [hΔ_ne])
  let Pi_γ : GL (Fin 2) (New.LocField w) := ι_loc Pi_δ
  have hZγ_eq : Z_γ = Z_δ.map ι_loc := Z_γ_eq_map_Z_δ hd hσ w hwσ hram hd8 γ_eff δ₀ hreg₀ hnorm_eff
  have hPiγ_Z : Pi_γ ∈ Z_γ := hZγ_eq ▸ ⟨Pi_δ, hPi_Z, rfl⟩
  have hσKw (k₁ : GL (Fin 2) (New.LocField w)) (hk₁ : k₁ ∈ K_w) : σ_loc k₁ ∈ K_w := by
    rw [mem_localIntGL_iff_det w] at hk₁ ⊢
    have hσv : ∀ x : New.LocField w, Valued.v (σ x) = Valued.v x :=
      New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective
    refine ⟨fun i j ↦ ?_, ?_⟩
    · change Valued.v (σ (k₁.1 i j)) ≤ 1; rw [hσv]; exact hk₁.1 i j
    · change Valued.v ((σ_loc k₁).1.det) = 1
      have hdt : (σ_loc k₁).1.det = σ k₁.1.det := by
        change (k₁.1.map σ).det = _; rw [Matrix.det_fin_two, Matrix.det_fin_two]
        simp [σ, map_sub, map_mul]
      rw [hdt, hσv]; exact hk₁.2
  have hσ_sc (ε : Fin 2) :
      σ_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε.val : ℤ))) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε.val : ℤ)) *
          Matrix.GeneralLinearGroup.scalar (Fin 2) ((-1 : (New.LocField w)ˣ) ^ (ε.val : ℤ)) := by
    have hpow : σ ((π : New.LocField w) ^ (ε.val : ℤ)) =
        (π : New.LocField w) ^ (ε.val : ℤ) * ((-1 : (New.LocField w)) ^ (ε.val : ℤ)) := by
      rw [map_zpow₀, hπσ, show -(π : New.LocField w) = (π : New.LocField w) * (-1) by ring, mul_zpow]
    have hunit : Units.map σ.toMonoidHom (π ^ (ε.val : ℤ)) =
        (π ^ (ε.val : ℤ)) * ((-1 : (New.LocField w)ˣ) ^ (ε.val : ℤ)) := Units.ext (by
      simpa [Units.val_zpow_eq_zpow_val] using hpow)
    have hmap : σ_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε.val : ℤ))) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map σ.toMonoidHom (π ^ (ε.val : ℤ))) := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [σ_loc, σ, Matrix.GeneralLinearGroup.map]
    rw [hmap, hunit, map_mul]
  have hneg1_K (ε : Fin 2) :
      Matrix.GeneralLinearGroup.scalar (Fin 2) ((-1 : (New.LocField w)ˣ) ^ (ε.val : ℤ)) ∈ K_w := by
    refine (mem_localIntGL_iff_det w _).mpr ⟨fun i j ↦ ?_, ?_⟩
    · change Valued.v ((Matrix.scalar (Fin 2) (((-1 : (New.LocField w)ˣ) ^ (ε.val : ℤ)).1)) i j) ≤ 1
      fin_cases i <;> fin_cases j <;> simp
    · change Valued.v ((Matrix.scalar (Fin 2) (((-1 : (New.LocField w)ˣ) ^ (ε.val : ℤ)).1)).det) = 1
      rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two, map_mul]
      simp
  have hcomm_sc (c₀ : (New.LocField w)ˣ) (M : GL (Fin 2) (New.LocField w)) :
      Matrix.GeneralLinearGroup.scalar (Fin 2) c₀ * M =
        M * Matrix.GeneralLinearGroup.scalar (Fin 2) c₀ := by
    apply Units.ext; rw [Units.val_mul, Units.val_mul, ← Matrix.ext_iff, Fin.forall_fin_two]
    simp_rw [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hball_sc (ε : Fin 2) (b : GL (Fin 2) (New.LocField w)) :
      matBallFn w k ((Pw * (Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε.val : ℤ)) * b))⁻¹ *
          γ_eff * σ_loc (Pw * (Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε.val : ℤ)) * b))) =
        matBallFn w k ((Pw * b)⁻¹ * γ_eff * σ_loc (Pw * b)) := by
    let Sε := Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε.val : ℤ))
    let Eε := Matrix.GeneralLinearGroup.scalar (Fin 2) ((-1 : (New.LocField w)ˣ) ^ (ε.val : ℤ))
    have heq : (Pw * (Sε * b))⁻¹ * γ_eff * σ_loc (Pw * (Sε * b)) =
        1 * ((Pw * b)⁻¹ * γ_eff * σ_loc (Pw * b)) * Eε := by
      rw [map_mul, map_mul, hσ_sc ε, one_mul]
      change b⁻¹ * Sε⁻¹ * Pw⁻¹ * γ_eff * (σ_loc Pw * (Sε * Eε * σ_loc b)) = _
      calc b⁻¹ * Sε⁻¹ * Pw⁻¹ * γ_eff * (σ_loc Pw * (Sε * Eε * σ_loc b))
          = b⁻¹ * (Sε⁻¹ * ((Pw⁻¹ * γ_eff * σ_loc Pw) * Sε)) * (Eε * σ_loc b) := by group
        _ = b⁻¹ * (Sε⁻¹ * (Sε * (Pw⁻¹ * γ_eff * σ_loc Pw))) * (σ_loc b * Eε) := by
              rw [← hcomm_sc (π ^ (ε.val : ℤ)) (Pw⁻¹ * γ_eff * σ_loc Pw),
                hcomm_sc ((-1 : (New.LocField w)ˣ) ^ (ε.val : ℤ)) (σ_loc b)]
        _ = (Pw * b)⁻¹ * γ_eff * σ_loc (Pw * b) * Eε := by
              rw [← mul_assoc Sε⁻¹, inv_mul_cancel, one_mul, map_mul]; group
    rw [heq]
    exact matBallFn_biinv w k _ 1 Eε K_w.one_mem (hneg1_K ε)
  let Q_w (ℓ : ℕ) := B₀_w ⧸ (locIntBallSubgroup w (ℓ : ℤ)).addSubgroupOf B₀_w
  let α_w := {p : Fin 2 × Σ ℓ : Fin (L_max + 1), Q_w ℓ.val // valid p.2.1 p.2.2.out.1}
  have hfin_Qw (ℓ : ℕ) : Finite (Q_w ℓ) := finite_locIntBall_quot w ℓ
  have hfin_αw : Finite α_w := inferInstance
  let _ : Fintype α_w := Fintype.ofFinite _
  let rep : α_w → GL (Fin 2) (New.LocField w) := fun a ↦
    Pw * (Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (a.1.1.val : ℤ)) *
      glUpperBot w (π ^ (a.1.2.1.val : ℤ)) 1 a.1.2.2.out.1)
  have hsc_Z_F (c : (New.LocField v)ˣ) : Matrix.GeneralLinearGroup.scalar (Fin 2) c ∈ Z_δ := by
    change Matrix.GeneralLinearGroup.scalar (Fin 2) c ∈ Subgroup.centralizer {δ₀}
    rintro g rfl
    apply Units.ext; rw [Units.val_mul, Units.val_mul, ← Matrix.ext_iff, Fin.forall_fin_two]
    simp_rw [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hsc_Z (c : (New.LocField v)ˣ) :
      ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) ∈ Z_γ :=
    hZγ_eq ▸ ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) c, hsc_Z_F c, rfl⟩
  have hιsc_comm (c : (New.LocField v)ˣ) (M : GL (Fin 2) (New.LocField w)) :
      ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * M =
        M * ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) := by
    have h1 : ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) =
        Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map ι.toMonoidHom c) := by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [ι_loc]
    rw [h1]; exact hcomm_sc _ M
  have hZ_conj_γ (z : GL (Fin 2) (New.LocField w)) (hz : z ∈ Z_γ) :
      z⁻¹ * γ_eff * σ_loc z = γ_eff := by
    have hz' : z * γ_eff * (σ_loc z)⁻¹ = γ_eff := hz
    calc z⁻¹ * γ_eff * σ_loc z = z⁻¹ * (z * γ_eff * (σ_loc z)⁻¹) * σ_loc z := by rw [hz']
      _ = γ_eff := by group
  have hcanon (g : GL (Fin 2) (New.LocField w))
      (hg : matBallFn w k (g⁻¹ * γ_eff * σ_loc g) = 1) :
      ∃ a : α_w, ∃ c : (New.LocField v)ˣ, ∃ k₁ ∈ K_w,
        g = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * rep a * k₁ :=
    elliptic_w_sum_canon hd hd8 hσ w hwσ hram k γ_eff hπv Pw L_max valid
      hvalid_ball hvalid_cong hσKw hball_sc hsc_Z hιsc_comm hZ_conj_γ g hg
  have hrep_ball (a : α_w) : matBallFn w k ((rep a)⁻¹ * γ_eff * σ_loc (rep a)) = 1 := by
    dsimp only [rep]
    rw [hball_sc a.1.1]
    exact hball_valid a.1.2.1 a.1.2.2.out.1 ((mem_locIntBallSubgroup_zero w).mp a.1.2.2.out.2) a.2
  have huniq {a b : α_w} {c : (New.LocField v)ˣ} {k₁ : GL (Fin 2) (New.LocField w)}
      (hk₁ : k₁ ∈ K_w)
      (heq : rep a = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * rep b * k₁) :
      a = b :=
    elliptic_w_sum_uniq w hram hπv Pw L_max valid hιsc_comm hk₁ heq
  have act_spec (z : GL (Fin 2) (New.LocField w)) (hz : z ∈ Z_γ) (a : α_w) :
      ∃ a' : α_w, ∃ c : (New.LocField v)ˣ, ∃ k₁ ∈ K_w,
        z * rep a = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * rep a' * k₁ := by
    refine hcanon (z * rep a) ?_
    rw [show (z * rep a)⁻¹ * γ_eff * σ_loc (z * rep a) =
        (rep a)⁻¹ * (z⁻¹ * γ_eff * σ_loc z) * σ_loc (rep a) by rw [map_mul]; group,
      hZ_conj_γ z hz]
    exact hrep_ball a
  let act (z : GL (Fin 2) (New.LocField w)) (hz : z ∈ Z_γ) (a : α_w) : α_w :=
    (act_spec z hz a).choose
  have hact_eq (z : GL (Fin 2) (New.LocField w)) (hz : z ∈ Z_γ) (a : α_w) :
      ∃ c : (New.LocField v)ˣ, ∃ k₁ ∈ K_w,
        z * rep a = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * rep (act z hz a) * k₁ :=
    (act_spec z hz a).choose_spec
  have hsc_mul (x y : (New.LocField v)ˣ) :
      ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) x) *
          ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) y) =
        ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (x * y)) := by
    rw [← map_mul, ← map_mul]
  have hsc_inv (x : (New.LocField v)ˣ) :
      (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) x))⁻¹ =
        ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) x⁻¹) := by
    rw [← map_inv, ← map_inv]
  let _ : MulAction M_γ α_w :=
    { smul := fun m a ↦ act m.1 (by
        have hm := m.2
        rw [hZγ_eq]; obtain ⟨m_F, hm_F, hm_eq⟩ := hm
        exact ⟨m_F, hm_F.1, hm_eq⟩) a
      one_smul := fun a ↦ by
        obtain ⟨c, k₁, hk₁, heq⟩ := hact_eq 1 Z_γ.one_mem a
        rw [one_mul] at heq
        exact (huniq hk₁ heq).symm
      mul_smul := fun m₁ m₂ a ↦ by
        have hm₁ : m₁.1 ∈ Z_γ := by
          rw [hZγ_eq]; obtain ⟨u, hu, hu_eq⟩ := m₁.2; exact ⟨u, hu.1, hu_eq⟩
        have hm₂ : m₂.1 ∈ Z_γ := by
          rw [hZγ_eq]; obtain ⟨u, hu, hu_eq⟩ := m₂.2; exact ⟨u, hu.1, hu_eq⟩
        have hm₁₂ : m₁.1 * m₂.1 ∈ Z_γ := Z_γ.mul_mem hm₁ hm₂
        obtain ⟨c₁₂, k₁₂, hk₁₂, h12⟩ := hact_eq (m₁.1 * m₂.1) hm₁₂ a
        obtain ⟨c₂, k₂, hk₂, h2⟩ := hact_eq m₂.1 hm₂ a
        obtain ⟨c₁, k₁, hk₁, h1⟩ := hact_eq m₁.1 hm₁ (act m₂.1 hm₂ a)
        have heq : rep (act (m₁.1 * m₂.1) hm₁₂ a) =
            ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁₂⁻¹ * c₁ * c₂)) *
              rep (act m₁.1 hm₁ (act m₂.1 hm₂ a)) * (k₁ * k₂ * k₁₂⁻¹) := by
          have hmul : ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁₂) *
                rep (act (m₁.1 * m₂.1) hm₁₂ a) * k₁₂ =
              ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)) *
                rep (act m₁.1 hm₁ (act m₂.1 hm₂ a)) * (k₁ * k₂) := by
            calc ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁₂) *
                  rep (act (m₁.1 * m₂.1) hm₁₂ a) * k₁₂
                = (m₁.1 * m₂.1) * rep a := h12.symm
              _ = m₁.1 * (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₂) *
                    rep (act m₂.1 hm₂ a) * k₂) := by rw [mul_assoc, h2]
              _ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₂) *
                    (m₁.1 * rep (act m₂.1 hm₂ a)) * k₂ := by
                    calc m₁.1 * (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₂) *
                          rep (act m₂.1 hm₂ a) * k₂)
                        = (m₁.1 * ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₂)) *
                            rep (act m₂.1 hm₂ a) * k₂ := by group
                      _ = (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₂) * m₁.1) *
                            rep (act m₂.1 hm₂ a) * k₂ := by rw [hιsc_comm c₂ m₁.1]
                      _ = _ := by group
              _ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₂) *
                    (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
                      rep (act m₁.1 hm₁ (act m₂.1 hm₂ a)) * k₁) * k₂ := by rw [h1]
              _ = _ := by
                    simp only [mul_assoc]
                    rw [← mul_assoc (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₂))
                      (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁)), hsc_mul c₂ c₁, mul_comm c₂ c₁]
          calc rep (act (m₁.1 * m₂.1) hm₁₂ a)
              = (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁₂))⁻¹ *
                  (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁₂) *
                    rep (act (m₁.1 * m₂.1) hm₁₂ a) * k₁₂) * k₁₂⁻¹ := by group
            _ = (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁₂⁻¹) *
                  ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂))) *
                  rep (act m₁.1 hm₁ (act m₂.1 hm₂ a)) * (k₁ * k₂ * k₁₂⁻¹) := by
                  rw [hmul, hsc_inv c₁₂]; group
            _ = _ := by rw [hsc_mul c₁₂⁻¹ (c₁ * c₂), ← mul_assoc c₁₂⁻¹ c₁ c₂]
        exact huniq (K_w.mul_mem (K_w.mul_mem hk₁ hk₂) (K_w.inv_mem hk₁₂)) heq }
  have hmZ (m : M_γ) : m.1 ∈ Z_γ := by
    rw [hZγ_eq]; obtain ⟨u, hu, hu_eq⟩ := m.2; exact ⟨u, hu.1, hu_eq⟩
  have hm_det (m : M_γ) : Valued.v (m.1.det : New.LocField w) = 1 := by
    obtain ⟨m_F, hm_F, hm_eq⟩ := m.2
    have hdt : (m.1.det : New.LocField w) = ι (m_F.det : New.LocField v) := by
      rw [← hm_eq]; simp [ι_loc, Matrix.GeneralLinearGroup.map, Matrix.det_fin_two, map_sub, map_mul]
    rw [hdt, v_locMap_ram_eq_sq w hram, ((hM₀_iff m_F).mp hm_F).2, one_pow]
  let τ_fun (a : α_w) : α_w := if Even d_Δ then a else act Pi_γ hPiγ_Z a
  have hτ_inv (a : α_w) : τ_fun (τ_fun a) = a :=
    elliptic_w_sum_tau_inv w hwσ d_Δ hΔ_ne γ_eff π Pw L_max valid hιsc_comm Pi_δ hPi_sq
      hPiγ_Z act hact_eq huniq a
  let τ : α_w ≃ α_w := ⟨τ_fun, τ_fun, hτ_inv, hτ_inv⟩
  have hZγ_comm : ∀ z₁ z₂ : GL (Fin 2) (New.LocField w), z₁ ∈ Z_γ → z₂ ∈ Z_γ → z₁ * z₂ = z₂ * z₁ := by
    intro z₁ z₂ hz₁ hz₂
    rw [hZγ_eq] at hz₁ hz₂
    obtain ⟨u₁, hu₁, rfl⟩ := hz₁
    obtain ⟨u₂, hu₂, rfl⟩ := hz₂
    rw [← map_mul, ← map_mul, hZ_comm u₁ u₂ hu₁ hu₂]
  have hτ_comm (m : M_γ) (a : α_w) : τ (m • a) = m • τ a :=
    elliptic_w_sum_tau_comm w hwσ d_Δ γ_eff π Pw L_max valid hιsc_comm M_γ hmZ Pi_γ hPiγ_Z
      hZγ_comm act hact_eq huniq (fun _ _ ↦ rfl) m a
  have hτ_free : c_Δ = 2 → ∀ (m : M_γ) (a : α_w), m • τ a ≠ a := fun hc2 m a ↦
    elliptic_w_sum_tau_free w hwσ hram d_Δ γ_eff π Pw L_max valid hιsc_comm M_γ hmZ hm_det
      Pi_δ hPi_det hPiγ_Z act hact_eq (fun _ _ ↦ rfl) hc2 m a
  have hStab (a : α_w) : (Z_γ ⊓ K_w.map (MulAut.conj (rep a)).toMonoidHom) ≤ M_γ ∧
      MulAction.stabilizer M_γ a =
        (Z_γ ⊓ K_w.map (MulAut.conj (rep a)).toMonoidHom).subgroupOf M_γ :=
    elliptic_w_sum_stab w hwσ hram δ₀ γ_eff π Pw L_max valid hιsc_comm hZγ_eq M₀ hM₀_iff
      hmZ hm_det act hact_eq huniq (fun _ _ ↦ rfl) a
  have hrel (a b : α_w) :
      DoubleCoset.mk Z_γ K_w (rep a) = DoubleCoset.mk Z_γ K_w (rep b) ↔
        if c_Δ = 1 then ∃ m : M_γ, m • a = b
        else (∃ m : M_γ, m • a = b) ∨ (∃ m : M_γ, m • τ a = b) :=
    elliptic_w_sum_rel w hwσ d_Δ hΔ_ne δ₀ γ_eff π Pw L_max valid hsc_Z_F hsc_Z hιsc_comm
      hZγ_eq hZγ_comm M₀ hM₀_iff hZ_dec hPi_Z hPiγ_Z hmZ act hact_eq huniq (fun _ _ ↦ rfl) a b
  let W (q : DoubleCoset.Quotient (Z_γ : Set (GL (Fin 2) (New.LocField w)))
      (K_w : Set (GL (Fin 2) (New.LocField w)))) : ℂ :=
    commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      matBallFn w k (q.out⁻¹ * γ_eff * σ_loc q.out)
  let f (_ : α_w) : ℂ := 1
  have hf_M (_ : M_γ) (_ : α_w) : (1 : ℂ) = 1 := rfl
  have hW_zero (q : DoubleCoset.Quotient (Z_γ : Set (GL (Fin 2) (New.LocField w)))
      (K_w : Set (GL (Fin 2) (New.LocField w))))
      (hnot : ∀ a : α_w, DoubleCoset.mk Z_γ K_w (rep a) ≠ q) : W q = 0 := by
    dsimp only [W]
    suffices h0 : matBallFn w k (q.out⁻¹ * γ_eff * σ_loc q.out) = 0 by rw [h0, mul_zero]
    by_contra hne0
    have hball1 : matBallFn w k (q.out⁻¹ * γ_eff * σ_loc q.out) = 1 := by
      dsimp only [matBallFn] at hne0 ⊢; split_ifs at hne0 ⊢ <;> [rfl; exact (hne0 rfl).elim]
    obtain ⟨a, c, k₁, hk₁, hq⟩ := hcanon q.out hball1
    refine hnot a ?_
    rw [← DoubleCoset.out_eq' q]
    exact DoubleCoset.eq.mpr ⟨ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c), hsc_Z c,
      k₁, hk₁, hq⟩
  have hW_val (a : α_w) :
      W (DoubleCoset.mk Z_γ K_w (rep a)) =
        commensIndex M_γ (Z_γ ⊓ K_w.map (MulAut.conj (rep a)).toMonoidHom) * f a := by
    let q := DoubleCoset.mk Z_γ K_w (rep a)
    have hmem : q.out ∈ DoubleCoset.doubleCoset (rep a) (Z_γ : Set _) K_w :=
      DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.eq.mp (DoubleCoset.out_eq' q).symm)
    rcases DoubleCoset.mem_doubleCoset.mp hmem with ⟨z, hzZ, k₁, hk₁, hq_out⟩
    dsimp only [W, f]
    have hconj_val : matBallFn w k (q.out⁻¹ * γ_eff * σ_loc q.out) =
        matBallFn w k ((rep a)⁻¹ * γ_eff * σ_loc (rep a)) := by
      rw [hq_out, map_mul, map_mul]
      calc matBallFn w k ((z * rep a * k₁)⁻¹ * γ_eff * (σ_loc z * σ_loc (rep a) * σ_loc k₁))
          = matBallFn w k (k₁⁻¹ * ((rep a)⁻¹ * (z⁻¹ * γ_eff * σ_loc z) * σ_loc (rep a)) * σ_loc k₁) := by
              congr 1; group
        _ = matBallFn w k ((rep a)⁻¹ * γ_eff * σ_loc (rep a)) := by
              rw [hZ_conj_γ z hzZ]
              exact matBallFn_biinv w k _ k₁⁻¹ (σ_loc k₁) (K_w.inv_mem hk₁) (hσKw k₁ hk₁)
    rw [hconj_val, hrep_ball a, hq_out, commensIndex_doubleCoset_eq Z_γ K_w hzZ hk₁, hmax_γ]
  have hdc := elliptic_doubleCoset_sum_eq Z_γ K_w M_γ c_Δ
    (by dsimp only [c_Δ]; split_ifs <;> simp) rep τ hτ_inv hτ_comm hτ_free hStab hrel W f hf_M hW_zero hW_val
  rw [hdc]
  dsimp only [f]
  have hfin_sub (ℓ : ℕ) : Finite {z : Q_w ℓ // ∀ h : ℓ ≤ L_max, valid ⟨ℓ, Nat.lt_succ_of_le h⟩ z.out.1} :=
    inferInstance
  let e_sig : α_w ≃ Fin 2 × Σ ℓ : Fin (L_max + 1), {z : Q_w ℓ.val // valid ℓ z.out.1} :=
    { toFun := fun a ↦ (a.1.1, ⟨a.1.2.1, ⟨a.1.2.2, a.2⟩⟩)
      invFun := fun p ↦ ⟨(p.1, ⟨p.2.1, p.2.2.1⟩), p.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfin_fib (ℓ : Fin (L_max + 1)) : Finite {z : Q_w ℓ.val // valid ℓ z.out.1} := inferInstance
  let _ (ℓ : Fin (L_max + 1)) : Fintype {z : Q_w ℓ.val // valid ℓ z.out.1} := Fintype.ofFinite _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_eq_nat_card, Nat.card_congr e_sig, Nat.card_prod, Nat.card_fin,
    Nat.cast_mul, Nat.cast_ofNat, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Fintype.card_eq_nat_card]

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
