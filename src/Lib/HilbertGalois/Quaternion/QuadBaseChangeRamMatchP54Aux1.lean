module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP52
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

abbrev WRepSet {d : ℕ} (w : New.FinPlace (quadExtField F d)) (L_max : ℕ)
    (valid : Fin (L_max + 1) → New.LocField w → Prop) :=
  {p : Fin 2 × Σ ℓ : Fin (L_max + 1),
    (locIntBallSubgroup w 0) ⧸ (locIntBallSubgroup w (ℓ.val : ℤ)).addSubgroupOf (locIntBallSubgroup w 0) //
    valid p.2.1 p.2.2.out.1}

abbrev wRep {d : ℕ} (w : New.FinPlace (quadExtField F d)) (π : (New.LocField w)ˣ)
    (Pw : GL (Fin 2) (New.LocField w)) (L_max : ℕ)
    (valid : Fin (L_max + 1) → New.LocField w → Prop)
    (a : WRepSet w L_max valid) : GL (Fin 2) (New.LocField w) :=
  Pw * (Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (a.1.1.val : ℤ)) *
    glUpperBot w (π ^ (a.1.2.1.val : ℤ)) 1 a.1.2.2.out.1)

lemma elliptic_w_sum_canon {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k : ℕ) (γ_eff : GL (Fin 2) (New.LocField w))
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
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
    (hσKw : ∀ k₁ ∈ New.localIntGL (Fin 2) w,
      Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) k₁ ∈
        New.localIntGL (Fin 2) w)
    (hball_sc : ∀ (ε : Fin 2) (b : GL (Fin 2) (New.LocField w)),
      matBallFn w k ((Pw * (Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε.val : ℤ)) * b))⁻¹ *
          γ_eff * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
            (Pw * (Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε.val : ℤ)) * b))) =
        matBallFn w k ((Pw * b)⁻¹ * γ_eff *
          Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) (Pw * b)))
    (hsc_Z : ∀ c : (New.LocField (w.below F))ˣ,
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c) ∈ twistedCentralizer w hwσ γ_eff)
    (hιsc_comm : ∀ (c : (New.LocField (w.below F))ˣ) (M : GL (Fin 2) (New.LocField w)),
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * M =
      M * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c))
    (hZ_conj_γ : ∀ z ∈ twistedCentralizer w hwσ γ_eff,
      z⁻¹ * γ_eff * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) z = γ_eff)
    (g : GL (Fin 2) (New.LocField w))
    (hg : matBallFn w k (g⁻¹ * γ_eff *
      Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) g) = 1) :
    let v := w.below F
    let ι_loc : GL (Fin 2) (New.LocField (w.below F)) →* GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
    ∃ a : WRepSet w L_max valid, ∃ c : (New.LocField v)ˣ, ∃ k₁ ∈ New.localIntGL (Fin 2) w,
      g = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * wRep w π Pw L_max valid a * k₁ := by
  intro v ι_loc
  let K_w := New.localIntGL (Fin 2) w
  let B₀_w := locIntBallSubgroup w 0
  let Q_w (ℓ : ℕ) := B₀_w ⧸ (locIntBallSubgroup w (ℓ : ℤ)).addSubgroupOf B₀_w
  let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
  obtain ⟨ε, ℓ, z, c, k₁, hk_eq⟩ := elliptic_w_vertex_decomp hd hd8 hσ w hwσ hram hπv (Pw⁻¹ * g)
  have hg_eq : g = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) *
      (Pw * (Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε.val : ℤ)) *
        glUpperBot w (π ^ ℓ) 1 z)) * k₁.1 := by
    calc g = Pw * (Pw⁻¹ * g) := by group
      _ = Pw * (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) *
            (Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε.val : ℤ)) *
              glUpperBot w (π ^ ℓ) 1 z) * k₁.1) := by rw [hk_eq]
      _ = (Pw * ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c)) *
            (Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε.val : ℤ)) *
              glUpperBot w (π ^ ℓ) 1 z) * k₁.1 := by group
      _ = _ := by rw [← hιsc_comm c Pw]; dsimp only [ι_loc]; group
  have hball_b : matBallFn w k ((Pw * glUpperBot w (π ^ ℓ) 1 z)⁻¹ * γ_eff *
      σ_loc (Pw * glUpperBot w (π ^ ℓ) 1 z)) = 1 := by
    rw [← hball_sc ε (glUpperBot w (π ^ ℓ) 1 z)]
    let b0 := Pw * (Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε.val : ℤ)) *
      glUpperBot w (π ^ ℓ) 1 z)
    have hsc_inv : (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c))⁻¹ * γ_eff *
        σ_loc (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c)) = γ_eff :=
      hZ_conj_γ _ (hsc_Z c)
    have heq_g : b0⁻¹ * γ_eff * σ_loc b0 =
        k₁.1 * (g⁻¹ * γ_eff * σ_loc g) * (σ_loc k₁.1)⁻¹ := by
      have hg_inv : g⁻¹ = k₁.1⁻¹ * b0⁻¹ * (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c))⁻¹ := by
        rw [hg_eq]; dsimp only [b0]; group
      have hσg : σ_loc g = σ_loc (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c)) *
          σ_loc b0 * σ_loc k₁.1 := by
        rw [hg_eq, map_mul, map_mul]
      rw [hg_inv, hσg]
      calc b0⁻¹ * γ_eff * σ_loc b0
          = b0⁻¹ * ((ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c))⁻¹ * γ_eff *
              σ_loc (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c))) * σ_loc b0 := by
                rw [hsc_inv]
        _ = k₁.1 * (k₁.1⁻¹ * b0⁻¹ * (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c))⁻¹ *
              γ_eff * (σ_loc (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c)) *
                σ_loc b0 * σ_loc k₁.1)) * (σ_loc k₁.1)⁻¹ := by group
    rw [heq_g, matBallFn_biinv w k _ k₁.1 (σ_loc k₁.1)⁻¹ k₁.2 (K_w.inv_mem (hσKw k₁.1 k₁.2))]
    exact hg
  obtain ⟨ℓ_fin, rfl, hz_le1, hz_val⟩ := hvalid_ball ℓ z hball_b
  let qz : Q_w ℓ_fin.val := QuotientAddGroup.mk ⟨z, (mem_locIntBallSubgroup_zero w).mpr hz_le1⟩
  have hq_diff : Valued.v (-z + qz.out.1) ≤ WithZero.exp (-(ℓ_fin.val : ℤ)) := by
    have h1 := QuotientAddGroup.eq.mp (Quotient.out_eq' qz)
    rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup] at h1
    rw [show -z + qz.out.1 = -((-qz.out + ⟨z, (mem_locIntBallSubgroup_zero w).mpr hz_le1⟩ : B₀_w).1) by
        simp [AddSubgroup.coe_add], Valuation.map_neg]
    exact h1
  have hqz_val : valid ℓ_fin qz.out.1 := by
    refine (hvalid_cong ℓ_fin z qz.out.1 hz_le1 ((mem_locIntBallSubgroup_zero w).mp qz.out.2) ?_).mp hz_val
    rw [show z - qz.out.1 = -(-z + qz.out.1) by ring, Valuation.map_neg]
    exact hq_diff
  let a : WRepSet w L_max valid := ⟨(ε, ⟨ℓ_fin, qz⟩), hqz_val⟩
  have hrep_eq : glUpperBot w (π ^ (ℓ_fin.val : ℤ)) 1 z =
      glUpperBot w (π ^ (ℓ_fin.val : ℤ)) 1 qz.out.1 *
        glUpperOne w ((π : New.LocField w) ^ (-(ℓ_fin.val : ℤ)) * (z - qz.out.1)) := by
    apply Units.ext; rw [Units.val_mul]
    have hu1 : (glUpperBot w (π ^ (ℓ_fin.val : ℤ)) 1 z).1 =
        !![(π : New.LocField w) ^ (ℓ_fin.val : ℤ), z; 0, 1] := by simp [glUpperBot]
    have hu2 : (glUpperBot w (π ^ (ℓ_fin.val : ℤ)) 1 qz.out.1).1 =
        !![(π : New.LocField w) ^ (ℓ_fin.val : ℤ), qz.out.1; 0, 1] := by simp [glUpperBot]
    have hu3 : (glUpperOne w ((π : New.LocField w) ^ (-(ℓ_fin.val : ℤ)) * (z - qz.out.1))).1 =
        !![1, (π : New.LocField w) ^ (-(ℓ_fin.val : ℤ)) * (z - qz.out.1); 0, 1] := rfl
    rw [hu1, hu2, hu3, ← Matrix.ext_iff, Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two]
    exact ⟨⟨by simp [Matrix.mul_apply, Fin.sum_univ_two],
        by
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Fin.isValue, mul_one, ← mul_assoc, ← zpow_add₀ π.ne_zero]
          simp⟩,
      ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two],
        by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩⟩
  have hu_K : glUpperOne w ((π : New.LocField w) ^ (-(ℓ_fin.val : ℤ)) * (z - qz.out.1)) ∈ K_w := by
    refine glUpperOne_mem w ?_
    rw [map_mul, map_zpow₀, hπv, ← WithZero.exp_zsmul,
      show (-(ℓ_fin.val : ℤ)) • (-1 : ℤ) = (ℓ_fin.val : ℤ) by simp,
      show z - qz.out.1 = -(-z + qz.out.1) by ring, Valuation.map_neg]
    calc WithZero.exp (ℓ_fin.val : ℤ) * Valued.v (-z + qz.out.1)
        ≤ WithZero.exp (ℓ_fin.val : ℤ) * WithZero.exp (-(ℓ_fin.val : ℤ)) :=
          mul_le_mul_of_nonneg_left hq_diff (WithZero.exp_pos (a := (ℓ_fin.val : ℤ))).le
      _ = 1 := by rw [← WithZero.exp_add]; simp
  exact ⟨a, c, _, K_w.mul_mem hu_K k₁.2, by dsimp only [wRep, a]; rw [hg_eq, hrep_eq]; group⟩

lemma elliptic_w_sum_uniq {d : ℕ} (w : New.FinPlace (quadExtField F d))
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    {π : (New.LocField w)ˣ} (hπv : Valued.v (π : New.LocField w) = WithZero.exp (-1))
    (Pw : GL (Fin 2) (New.LocField w)) (L_max : ℕ)
    (valid : Fin (L_max + 1) → New.LocField w → Prop)
    (hιsc_comm : ∀ (c : (New.LocField (w.below F))ˣ) (M : GL (Fin 2) (New.LocField w)),
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * M =
      M * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c))
    {a b : WRepSet w L_max valid}
    {c : (New.LocField (w.below F))ˣ} {k₁ : GL (Fin 2) (New.LocField w)}
    (hk₁ : k₁ ∈ New.localIntGL (Fin 2) w)
    (heq : wRep w π Pw L_max valid a =
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * wRep w π Pw L_max valid b * k₁) :
    a = b := by
  let ι_loc : GL (Fin 2) (New.LocField (w.below F)) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
  rcases a with ⟨⟨ε₁, ⟨ℓ₁, z₁⟩⟩, hz₁⟩
  rcases b with ⟨⟨ε₂, ⟨ℓ₂, z₂⟩⟩, hz₂⟩
  have heq' : Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε₁.val : ℤ)) *
        glUpperBot w (π ^ (ℓ₁.val : ℤ)) 1 z₁.out.1 =
      ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) *
        (Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε₂.val : ℤ)) *
          glUpperBot w (π ^ (ℓ₂.val : ℤ)) 1 z₂.out.1) * k₁ := by
    have heq0 : Pw * (Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε₁.val : ℤ)) *
          glUpperBot w (π ^ (ℓ₁.val : ℤ)) 1 z₁.out.1) =
        Pw * (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) *
          (Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε₂.val : ℤ)) *
            glUpperBot w (π ^ (ℓ₂.val : ℤ)) 1 z₂.out.1) * k₁) := by
      calc Pw * _ = wRep w π Pw L_max valid ⟨(ε₁, ⟨ℓ₁, z₁⟩), hz₁⟩ := rfl
        _ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c) *
              (Pw * (Matrix.GeneralLinearGroup.scalar (Fin 2) (π ^ (ε₂.val : ℤ)) *
                glUpperBot w (π ^ (ℓ₂.val : ℤ)) 1 z₂.out.1)) * k₁ := heq
        _ = _ := by rw [← mul_assoc (ι_loc _) Pw, hιsc_comm c Pw]; dsimp only [ι_loc]; group
    exact mul_left_cancel heq0
  obtain ⟨_, hε, hℓ, hdiff⟩ := elliptic_w_vertex_unique w hram hπv ε₁ ε₂ ℓ₁.val ℓ₂.val
    z₁.out.1 z₂.out.1 c k₁ hk₁ heq'
  have hℓ_fin : ℓ₁ = ℓ₂ := Fin.ext (by omega)
  subst hε; subst hℓ_fin
  have hq_eq : z₁ = z₂ := by
    rw [← Quotient.out_eq' z₁, ← Quotient.out_eq' z₂]
    refine QuotientAddGroup.eq.mpr ?_
    rw [AddSubgroup.mem_addSubgroupOf, mem_locIntBallSubgroup]
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    rw [show -(z₁.out.1) + z₂.out.1 = -(z₁.out.1 - z₂.out.1) by ring, Valuation.map_neg]
    exact hdiff
  subst hq_eq
  rfl

lemma elliptic_w_sum_tau_inv {d : ℕ} (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (d_Δ : ℕ) {Δ : New.LocField (w.below F)} (hΔ_ne : Δ ≠ 0)
    (γ_eff : GL (Fin 2) (New.LocField w)) (π : (New.LocField w)ˣ)
    (Pw : GL (Fin 2) (New.LocField w)) (L_max : ℕ)
    (valid : Fin (L_max + 1) → New.LocField w → Prop)
    (hιsc_comm : ∀ (c : (New.LocField (w.below F))ˣ) (M : GL (Fin 2) (New.LocField w)),
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * M =
      M * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c))
    (Pi_δ : GL (Fin 2) (New.LocField (w.below F)))
    (hPi_sq : Pi_δ ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 Δ hΔ_ne))
    (hPiγ_Z : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) Pi_δ ∈
      twistedCentralizer w hwσ γ_eff)
    (act : ∀ z ∈ twistedCentralizer w hwσ γ_eff, WRepSet w L_max valid → WRepSet w L_max valid)
    (hact_eq : ∀ (z : GL (Fin 2) (New.LocField w)) (hz : z ∈ twistedCentralizer w hwσ γ_eff) a,
      ∃ c : (New.LocField (w.below F))ˣ, ∃ k₁ ∈ New.localIntGL (Fin 2) w,
        z * wRep w π Pw L_max valid a =
        Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
          (Matrix.GeneralLinearGroup.scalar (Fin 2) c) *
          wRep w π Pw L_max valid (act z hz a) * k₁)
    (huniq : ∀ {a b : WRepSet w L_max valid} {c : (New.LocField (w.below F))ˣ}
      {k₁ : GL (Fin 2) (New.LocField w)}, k₁ ∈ New.localIntGL (Fin 2) w →
      wRep w π Pw L_max valid a =
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * wRep w π Pw L_max valid b * k₁ → a = b)
    (a : WRepSet w L_max valid) :
    let ι_loc : GL (Fin 2) (New.LocField (w.below F)) →* GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
    let Pi_γ := ι_loc Pi_δ
    let τ_fun := fun x ↦ if Even d_Δ then x else act Pi_γ hPiγ_Z x
    τ_fun (τ_fun a) = a := by
  intro ι_loc Pi_γ τ_fun
  let v := w.below F
  let K_w := New.localIntGL (Fin 2) w
  let rep := wRep w π Pw L_max valid
  have hsc_mul (x y : (New.LocField v)ˣ) :
      ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) x) *
          ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) y) =
        ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (x * y)) := by
    rw [← map_mul, ← map_mul]
  have hsc_inv (x : (New.LocField v)ˣ) :
      (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) x))⁻¹ =
        ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) x⁻¹) := by
    rw [← map_inv, ← map_inv]
  dsimp only [τ_fun]
  split_ifs with he
  · rfl
  · obtain ⟨c₁, k₁, hk₁, h1⟩ := hact_eq Pi_γ hPiγ_Z a
    obtain ⟨c₂, k₂, hk₂, h2⟩ := hact_eq Pi_γ hPiγ_Z (act Pi_γ hPiγ_Z a)
    have hPi_γ_sq : Pi_γ ^ 2 = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 Δ hΔ_ne)) := by
      dsimp only [Pi_γ]; rw [← map_pow, hPi_sq]
    have hsq : Pi_γ * (Pi_γ * rep a) = (Pi_γ ^ 2) * rep a := by rw [pow_two, mul_assoc]
    rw [hPi_γ_sq] at hsq
    have heq : rep (act Pi_γ hPiγ_Z (act Pi_γ hPiγ_Z a)) =
        ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₂⁻¹ * c₁⁻¹ * Units.mk0 Δ hΔ_ne)) *
          rep a * (k₁⁻¹ * k₂⁻¹) := by
      have hmul : ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)) *
            rep (act Pi_γ hPiγ_Z (act Pi_γ hPiγ_Z a)) * (k₂ * k₁) =
          ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 Δ hΔ_ne)) * rep a := by
        calc ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)) *
              rep (act Pi_γ hPiγ_Z (act Pi_γ hPiγ_Z a)) * (k₂ * k₁)
            = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
                (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₂) *
                  rep (act Pi_γ hPiγ_Z (act Pi_γ hPiγ_Z a)) * k₂) * k₁ := by
                  rw [← hsc_mul c₁ c₂]; group
          _ = ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
                (Pi_γ * rep (act Pi_γ hPiγ_Z a)) * k₁ := by rw [← h2]
          _ = Pi_γ * (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
                rep (act Pi_γ hPiγ_Z a) * k₁) := by
                rw [← mul_assoc (ι_loc _), hιsc_comm c₁ Pi_γ]; dsimp only [ι_loc]; group
          _ = Pi_γ * (Pi_γ * rep a) := by rw [← h1]
          _ = _ := hsq
      calc rep (act Pi_γ hPiγ_Z (act Pi_γ hPiγ_Z a))
          = (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)))⁻¹ *
              (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)) *
                rep (act Pi_γ hPiγ_Z (act Pi_γ hPiγ_Z a)) * (k₂ * k₁)) * (k₂ * k₁)⁻¹ := by group
        _ = (ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)⁻¹) *
              ι_loc (Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 Δ hΔ_ne))) *
              rep a * (k₁⁻¹ * k₂⁻¹) := by
            rw [hmul, hsc_inv (c₁ * c₂), mul_inv_rev]; group
        _ = _ := by rw [hsc_mul, mul_inv_rev]
    exact huniq (K_w.mul_mem (K_w.inv_mem hk₁) (K_w.inv_mem hk₂)) heq

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
