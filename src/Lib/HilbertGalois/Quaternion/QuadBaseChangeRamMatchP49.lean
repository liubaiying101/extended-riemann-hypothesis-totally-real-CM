module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP26
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP32
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP09
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP45
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP46
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP47
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP48
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP49Aux2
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

lemma elliptic_F_sum_eq {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (hd8 : d % 8 = 1) (hd : 0 < d)
    (k d_Δ : ℕ) {t Δ : New.LocField (w.below F)}
    (ht_le : Valued.v t ≤ 1) (hΔ_ns : ¬ IsSquare Δ)
    (hΔ_v : Valued.v Δ = WithZero.exp (-(d_Δ : ℤ)))
    (_hk_le : k ≤ d_Δ) (hdet_v : Valued.v (t ^ 2 - Δ) = WithZero.exp (-(k : ℤ)))
    (δ₀ : GL (Fin 2) (New.LocField (w.below F))) (hδ₀ : δ₀.1 = !![t, Δ; 1, t])
    (γ₀ : GL (Fin 2) (New.LocField w))
    (hnorm₀ : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ₀ =
      γ₀ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ₀)
    (φ : GL (Fin 2) (New.LocField (w.below F)) → ℂ)
    (hφ_conj : ∀ g k₁, k₁ ∈ New.localIntGL (Fin 2) (w.below F) → φ (k₁⁻¹ * g * k₁) = φ g)
    (hφ_supp : ∀ g, φ g ≠ 0 → matBallFn (w.below F) k g ≠ 0) :
    let v := w.below F
    let K_v := New.localIntGL (Fin 2) v
    let Z_δ := Subgroup.centralizer {δ₀}
    let B₀ := locIntBallSubgroup v 0
    let α_v := {p : Σ m : Fin (d_Δ + 1), B₀ ⧸ (locIntBallSubgroup v (m.1 : ℤ)).addSubgroupOf B₀ //
      Valued.v p.2.out.1 ≤ WithZero.exp (-(((p.1.val + 1) / 2 : ℕ) : ℤ))}
    let rep : α_v → GL (Fin 2) (New.LocField v) :=
      fun a ↦ glUpperBot v ((New.uniformizer v) ^ (a.1.1.val : ℤ)) 1 a.1.2.out.1
    let c_Δ : ℕ := if Even d_Δ then 1 else 2
    ∀ [Fintype α_v],
    (c_Δ : ℂ) * (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      φ (q.out⁻¹ * δ₀ * q.out)) = ∑ a : α_v, φ ((rep a)⁻¹ * δ₀ * rep a) := by
  intro v K_v Z_δ B₀ α_v rep c_Δ _
  let ϖ : (New.LocField v)ˣ := New.uniformizer v
  have h2v : Valued.v (2 : New.LocField v) = 1 := v_two_eq_one_of_ram hd8 w hram
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_ns ⟨0, by simp [h0]⟩
  obtain ⟨hM₀_iff, hmax_δ, -, hZ_comm⟩ :=
    elliptic_maxCompactSubgroup_eq hσ w hwσ hram hd8 hd hΔ_ns hΔ_v δ₀ hδ₀ γ₀ hnorm₀
  obtain ⟨hPi_Z, hPi_sq, hPi_det, hZ_dec⟩ := elliptic_Z_δ_decomp v h2v hΔ_ns hΔ_v δ₀ hδ₀
  let T_r := glDiagUnit v (ϖ ^ (d_Δ / 2)) 1
  let M₀ : Subgroup (GL (Fin 2) (New.LocField v)) := Z_δ ⊓ K_v.map (MulAut.conj T_r).toMonoidHom
  let Pi_δ : GL (Fin 2) (New.LocField v) := Matrix.GeneralLinearGroup.mk'' !![0, Δ; 1, 0]
    (by rw [Matrix.det_fin_two_of]; simp [hΔ_ne])
  have _ : Valued.v (δ₀.det : New.LocField v) = WithZero.exp (-(k : ℤ)) := by
    change Valued.v δ₀.1.det = _
    rw [hδ₀, Matrix.det_fin_two_of, mul_one, ← sq]; exact hdet_v
  let act (z : GL (Fin 2) (New.LocField v)) (hz : z ∈ Z_δ) (a : α_v) : α_v :=
    ellipticFAct v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ z hz a
  have hact_eq (z : GL (Fin 2) (New.LocField v)) (hz : z ∈ Z_δ) (a : α_v) :
      ∃ c : (New.LocField v)ˣ, ∃ k₁ ∈ K_v,
        z * rep a = Matrix.GeneralLinearGroup.scalar (Fin 2) c * rep (act z hz a) * k₁ :=
    elliptic_F_act_eq v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ z hz a
  let _ : MulAction M₀ α_v :=
    { smul := fun m a ↦ act m.1 m.2.1 a
      one_smul := elliptic_F_act_one v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀
      mul_smul := fun m₁ m₂ a ↦
        elliptic_F_act_mul v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ m₁.2.1 m₂.2.1 a }
  let τ_fun (a : α_v) : α_v := if Even d_Δ then a else act Pi_δ hPi_Z a
  have hτ_inv (a : α_v) : τ_fun (τ_fun a) = a := by
    dsimp only [τ_fun]
    split_ifs with he
    · rfl
    · exact elliptic_F_tau_inv_aux v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ Pi_δ hPi_Z hPi_sq a
  let τ : α_v ≃ α_v := ⟨τ_fun, τ_fun, hτ_inv, hτ_inv⟩
  have hτ_comm (m : M₀) (a : α_v) : τ (m • a) = m • τ a := by
    change τ_fun (act m.1 m.2.1 a) = act m.1 m.2.1 (τ_fun a)
    dsimp only [τ_fun]
    split_ifs with he
    · rfl
    · exact elliptic_F_tau_comm_aux v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ Pi_δ hPi_Z hZ_comm m.2.1 a
  have hτ_free : c_Δ = 2 → ∀ (m : M₀) (a : α_v), m • τ a ≠ a := by
    intro hc2 m a
    have ho : ¬ Even d_Δ := by
      dsimp only [c_Δ] at hc2
      intro he; rw [ite_eq_left he] at hc2; omega
    have hτa : τ a = act Pi_δ hPi_Z a := by simp [τ, τ_fun, ho]
    rw [hτa]
    exact elliptic_F_tau_free_aux v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ Pi_δ hPi_Z hPi_det ho
      m.2.1 ((hM₀_iff m.1).mp m.2).2 a
  have hStab (a : α_v) : (Z_δ ⊓ K_v.map (MulAut.conj (rep a)).toMonoidHom) ≤ M₀ ∧
      MulAction.stabilizer M₀ a =
        (Z_δ ⊓ K_v.map (MulAut.conj (rep a)).toMonoidHom).subgroupOf M₀ := by
    have hle : Z_δ ⊓ K_v.map (MulAut.conj (rep a)).toMonoidHom ≤ M₀ := by
      rintro z ⟨hzZ, k, hkK, hzk⟩
      rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hzk
      refine (hM₀_iff z).mpr ⟨hzZ, ?_⟩
      have hd_eq : (z.det : New.LocField v) = (k.det : New.LocField v) := by
        rw [← hzk]; exact conj_det_eq (rep a) k
      rw [hd_eq]; exact ((mem_localIntGL_iff_det v k).mp hkK).2
    refine ⟨hle, ?_⟩
    ext m
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf]
    change act m.1 m.2.1 a = a ↔ m.1 ∈ Z_δ ∧ m.1 ∈ K_v.map (MulAut.conj (rep a)).toMonoidHom
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · intro hm
      refine ⟨m.2.1, ?_⟩
      obtain ⟨c, k₁, hk₁, heq⟩ := hact_eq m.1 m.2.1 a
      rw [hm] at heq
      have hconj : (rep a)⁻¹ * m.1 * rep a = Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₁ := by
        calc (rep a)⁻¹ * m.1 * rep a
            = (rep a)⁻¹ * (m.1 * rep a) := by group
          _ = (rep a)⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) c * rep a * k₁) := by rw [heq]
          _ = ((rep a)⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) c) * rep a * k₁ := by group
          _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) c * (rep a)⁻¹) * rep a * k₁ := by
                rw [elliptic_F_sc_comm v c (rep a)⁻¹]
          _ = Matrix.GeneralLinearGroup.scalar (Fin 2) c * k₁ := by group
      have hc_v : Valued.v (c : New.LocField v) = 1 := by
        have hdet_m : Valued.v (m.1.det : New.LocField v) = 1 := ((hM₀_iff m.1).mp m.2).2
        have hdet_eq := congrArg (fun g : GL (Fin 2) (New.LocField v) ↦ Valued.v (g.det : New.LocField v)) hconj
        have hl : Valued.v (((rep a)⁻¹ * m.1 * rep a).det : New.LocField v) = 1 := by
          rw [det_conj_eq (rep a) m.1]; exact hdet_m
        have hsc_det : Valued.v ((Matrix.GeneralLinearGroup.scalar (Fin 2) c).det : New.LocField v) =
            Valued.v (c : New.LocField v) ^ 2 := by
          change Valued.v ((Matrix.scalar (Fin 2) c.1).det) = _
          rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two, ← sq, map_pow]
        rw [hl, map_mul, Units.val_mul, map_mul, hsc_det, ((mem_localIntGL_iff_det v k₁).mp hk₁).2,
          mul_one] at hdet_eq
        by_contra! hne1
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · exact (pow_lt_one₀ zero_le hlt two_ne_zero).ne hdet_eq.symm
        · exact (one_lt_pow₀ hgt two_ne_zero).ne' hdet_eq.symm
      have hsc_K : Matrix.GeneralLinearGroup.scalar (Fin 2) c ∈ K_v := by
        refine (mem_localIntGL_iff_det v _).mpr ⟨fun i j ↦ ?_, ?_⟩
        · change Valued.v ((Matrix.scalar (Fin 2) c.1) i j) ≤ 1
          fin_cases i <;> fin_cases j <;> simp [hc_v]
        · change Valued.v ((Matrix.scalar (Fin 2) c.1).det) = 1
          rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two, map_mul, hc_v, mul_one]
      exact ⟨(rep a)⁻¹ * m.1 * rep a, hconj ▸ K_v.mul_mem hsc_K hk₁, by group⟩
    · rintro ⟨_, k, hkK, hmk⟩
      have hmeq : rep a = (m.1 * rep a) * k⁻¹ := by rw [← hmk]; group
      obtain ⟨c, k₁, hk₁, h1⟩ := hact_eq m.1 m.2.1 a
      exact (elliptic_F_uniq v d_Δ (K_v.mul_mem hk₁ (K_v.inv_mem hkK)) (by
        calc rep a = (m.1 * rep a) * k⁻¹ := hmeq
          _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) c * rep (act m.1 m.2.1 a) * k₁) * k⁻¹ := by
                rw [h1]
          _ = Matrix.GeneralLinearGroup.scalar (Fin 2) c * rep (act m.1 m.2.1 a) * (k₁ * k⁻¹) := by
                group)).symm
  have hsc_Z (c : (New.LocField v)ˣ) : Matrix.GeneralLinearGroup.scalar (Fin 2) c ∈ Z_δ := by
    change Matrix.GeneralLinearGroup.scalar (Fin 2) c ∈ Subgroup.centralizer {δ₀}
    rintro g rfl; exact (elliptic_F_sc_comm v c g).symm
  have hrel (a b : α_v) :
      DoubleCoset.mk Z_δ K_v (rep a) = DoubleCoset.mk Z_δ K_v (rep b) ↔
        if c_Δ = 1 then ∃ m : M₀, m • a = b
        else (∃ m : M₀, m • a = b) ∨ (∃ m : M₀, m • τ a = b) := by
    rw [DoubleCoset.eq]
    constructor
    · rintro ⟨z, hzZ, k₁, hk₁, heq⟩
      have heq' : rep b = z * rep a * k₁ := heq
      rcases hZ_dec z hzZ with ⟨c, hdet_c⟩ | ⟨ho, c, hdet_c⟩
      · let m₀ : M₀ := ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) c * z,
          (hM₀_iff _).mpr ⟨Z_δ.mul_mem (hsc_Z c) hzZ, hdet_c⟩⟩
        obtain ⟨c₁, k₂, hk₂, h1⟩ := hact_eq m₀.1 m₀.2.1 a
        have hm_ab : m₀ • a = b := by
          refine (elliptic_F_uniq v d_Δ (c := c⁻¹ * c₁) (K_v.mul_mem hk₂ hk₁) ?_).symm
          calc rep b = Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ *
                (m₀.1 * rep a) * k₁ := by
                  rw [heq']; dsimp only [m₀]; rw [map_inv]; group
            _ = Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ *
                  (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ * rep (act m₀.1 m₀.2.1 a) * k₂) * k₁ := by
                  rw [h1]
            _ = Matrix.GeneralLinearGroup.scalar (Fin 2) (c⁻¹ * c₁) *
                  rep (act m₀.1 m₀.2.1 a) * (k₂ * k₁) := by rw [map_mul]; group
        split_ifs
        · exact ⟨m₀, hm_ab⟩
        · exact Or.inl ⟨m₀, hm_ab⟩
      · have hne : ¬ Even d_Δ := Nat.not_even_iff_odd.mpr ho
        have hc2 : c_Δ ≠ 1 := by simp [c_Δ, hne]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc2]; right
        let m₀ : M₀ := ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) c * Pi_δ⁻¹ * z,
          (hM₀_iff _).mpr ⟨Z_δ.mul_mem (Z_δ.mul_mem (hsc_Z c) (Z_δ.inv_mem hPi_Z)) hzZ, hdet_c⟩⟩
        have hτa : τ a = act Pi_δ hPi_Z a := by simp [τ, τ_fun, hne]
        obtain ⟨c₁, k₂, hk₂, h1⟩ := hact_eq Pi_δ hPi_Z a
        obtain ⟨c₂, k₃, hk₃, h2⟩ := hact_eq m₀.1 m₀.2.1 (act Pi_δ hPi_Z a)
        refine ⟨m₀, (elliptic_F_uniq v d_Δ (c := c⁻¹ * c₁ * c₂)
          (K_v.mul_mem hk₃ (K_v.mul_mem hk₂ hk₁)) ?_).symm⟩
        rw [hτa]
        have hz_pi : Pi_δ⁻¹ * z * Pi_δ = z := by
          calc Pi_δ⁻¹ * z * Pi_δ = Pi_δ⁻¹ * (z * Pi_δ) := by group
            _ = Pi_δ⁻¹ * (Pi_δ * z) := by rw [hZ_comm z Pi_δ hzZ hPi_Z]
            _ = z := by group
        calc rep b = Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ *
              (m₀.1 * (Pi_δ * rep a)) * k₁ := by
                rw [heq']; dsimp only [m₀]; rw [map_inv]
                calc z * rep a * k₁ = Pi_δ⁻¹ * z * Pi_δ * rep a * k₁ := by rw [hz_pi]
                  _ = _ := by group
          _ = Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ *
                (m₀.1 * (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ *
                  rep (act Pi_δ hPi_Z a) * k₂)) * k₁ := by rw [h1]
          _ = Matrix.GeneralLinearGroup.scalar (Fin 2) (c⁻¹ * c₁) *
                (m₀.1 * rep (act Pi_δ hPi_Z a)) * (k₂ * k₁) := by
                calc Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ *
                      (m₀.1 * (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ *
                        rep (act Pi_δ hPi_Z a) * k₂)) * k₁
                    = Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ *
                        ((m₀.1 * Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
                          rep (act Pi_δ hPi_Z a) * k₂) * k₁ := by group
                  _ = Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ *
                        ((Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ * m₀.1) *
                          rep (act Pi_δ hPi_Z a) * k₂) * k₁ := by rw [elliptic_F_sc_comm v c₁ m₀.1]
                  _ = (Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ *
                        Matrix.GeneralLinearGroup.scalar (Fin 2) c₁) *
                        (m₀.1 * rep (act Pi_δ hPi_Z a)) * (k₂ * k₁) := by group
                  _ = _ := by rw [← MonoidHom.map_mul (Matrix.GeneralLinearGroup.scalar (Fin 2))]
          _ = Matrix.GeneralLinearGroup.scalar (Fin 2) (c⁻¹ * c₁ * c₂) *
                rep (act m₀.1 m₀.2.1 (act Pi_δ hPi_Z a)) * (k₃ * (k₂ * k₁)) := by
                rw [h2]
                calc Matrix.GeneralLinearGroup.scalar (Fin 2) (c⁻¹ * c₁) *
                      (Matrix.GeneralLinearGroup.scalar (Fin 2) c₂ *
                        rep (act m₀.1 m₀.2.1 (act Pi_δ hPi_Z a)) * k₃) * (k₂ * k₁)
                    = (Matrix.GeneralLinearGroup.scalar (Fin 2) (c⁻¹ * c₁) *
                        Matrix.GeneralLinearGroup.scalar (Fin 2) c₂) *
                        rep (act m₀.1 m₀.2.1 (act Pi_δ hPi_Z a)) * (k₃ * (k₂ * k₁)) := by group
                  _ = _ := by rw [← MonoidHom.map_mul (Matrix.GeneralLinearGroup.scalar (Fin 2))]
    · intro h
      have hcases : (∃ m : M₀, m • a = b) ∨ (¬ Even d_Δ ∧ ∃ m : M₀, m • τ a = b) := by
        rcases Nat.even_or_odd d_Δ with he | ho
        · have hc1 : c_Δ = 1 := ite_eq_left_iff.mpr fun h ↦ absurd he h
          rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hc1 h0] at h
          exact Or.inl h
        · have hne : ¬ Even d_Δ := Nat.not_even_iff_odd.mpr ho
          have hc2 : c_Δ ≠ 1 := by simp [c_Δ, hne]
          rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hc2] at h
          rcases h with hm | hm
          · exact Or.inl hm
          · exact Or.inr ⟨hne, hm⟩
      rcases hcases with ⟨m, rfl⟩ | ⟨hne, m, rfl⟩
      · obtain ⟨c, k₁, hk₁, heq⟩ := hact_eq m.1 m.2.1 a
        refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ * m.1,
          Z_δ.mul_mem (hsc_Z c⁻¹) m.2.1, k₁⁻¹, K_v.inv_mem hk₁, ?_⟩
        change rep (act m.1 m.2.1 a) = _
        rw [mul_assoc _ m.1 (rep a), heq, map_inv]; group
      · have hτa : τ a = act Pi_δ hPi_Z a := by simp [τ, τ_fun, hne]
        rw [hτa]
        obtain ⟨c₁, k₁, hk₁, h1⟩ := hact_eq Pi_δ hPi_Z a
        obtain ⟨c₂, k₂, hk₂, h2⟩ := hact_eq m.1 m.2.1 (act Pi_δ hPi_Z a)
        refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂)⁻¹ * (m.1 * Pi_δ),
          Z_δ.mul_mem (hsc_Z _) (Z_δ.mul_mem m.2.1 hPi_Z), (k₂ * k₁)⁻¹,
          K_v.inv_mem (K_v.mul_mem hk₂ hk₁), ?_⟩
        have hmul : m.1 * Pi_δ * rep a =
            Matrix.GeneralLinearGroup.scalar (Fin 2) (c₁ * c₂) *
              rep (act m.1 m.2.1 (act Pi_δ hPi_Z a)) * (k₂ * k₁) := by
          calc m.1 * Pi_δ * rep a = m.1 * (Pi_δ * rep a) := by group
            _ = m.1 * (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ *
                  rep (act Pi_δ hPi_Z a) * k₁) := by rw [h1]
            _ = Matrix.GeneralLinearGroup.scalar (Fin 2) c₁ *
                  (m.1 * rep (act Pi_δ hPi_Z a)) * k₁ := by
                  rw [← mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin 2) c₁),
                    elliptic_F_sc_comm v c₁ m.1]; group
            _ = _ := by rw [h2, map_mul]; group
        change rep (act m.1 m.2.1 (act Pi_δ hPi_Z a)) = _
        rw [mul_assoc _ (m.1 * Pi_δ) (rep a), hmul, map_inv]; group
  let W (q : DoubleCoset.Quotient (Z_δ : Set (GL (Fin 2) (New.LocField v)))
      (K_v : Set (GL (Fin 2) (New.LocField v)))) : ℂ :=
    commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      φ (q.out⁻¹ * δ₀ * q.out)
  let f (a : α_v) : ℂ := φ ((rep a)⁻¹ * δ₀ * rep a)
  have hf_dc {x y : GL (Fin 2) (New.LocField v)}
      (hmk : DoubleCoset.mk Z_δ K_v x = DoubleCoset.mk Z_δ K_v y) :
      φ (x⁻¹ * δ₀ * x) = φ (y⁻¹ * δ₀ * y) := by
    rcases DoubleCoset.eq.mp hmk with ⟨z, hzZ, k₁, hk₁, heq⟩
    have hzd : z⁻¹ * δ₀ * z = δ₀ := by
      have hcm : δ₀ * z = z * δ₀ := hzZ δ₀ rfl
      calc z⁻¹ * δ₀ * z = z⁻¹ * (δ₀ * z) := by group
        _ = z⁻¹ * (z * δ₀) := by rw [hcm]
        _ = δ₀ := by group
    have hconj : y⁻¹ * δ₀ * y = k₁⁻¹ * (x⁻¹ * δ₀ * x) * k₁ := by
      rw [heq]; calc (z * x * k₁)⁻¹ * δ₀ * (z * x * k₁)
          = k₁⁻¹ * (x⁻¹ * (z⁻¹ * δ₀ * z) * x) * k₁ := by group
        _ = _ := by rw [hzd]
    rw [hconj, hφ_conj _ k₁ hk₁]
  have hf_M (m : M₀) (a : α_v) : f (m • a) = f a := by
    refine (hf_dc (DoubleCoset.eq.mpr ?_)).symm
    obtain ⟨c, k₁, hk₁, heq⟩ := hact_eq m.1 m.2.1 a
    refine ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ * m.1,
      Z_δ.mul_mem (hsc_Z c⁻¹) m.2.1, k₁⁻¹, K_v.inv_mem hk₁, ?_⟩
    change rep (act m.1 m.2.1 a) = _
    rw [mul_assoc _ m.1 (rep a), heq, map_inv]; group
  have hW_zero (q : DoubleCoset.Quotient (Z_δ : Set (GL (Fin 2) (New.LocField v)))
      (K_v : Set (GL (Fin 2) (New.LocField v))))
      (hnot : ∀ a : α_v, DoubleCoset.mk Z_δ K_v (rep a) ≠ q) : W q = 0 := by
    dsimp only [W]
    suffices hφ0 : φ (q.out⁻¹ * δ₀ * q.out) = 0 by rw [hφ0, mul_zero]
    by_contra hne0
    have hball0 := hφ_supp _ hne0
    have hball_q : ∀ i j : Fin 2, Valued.v ((q.out⁻¹ * δ₀ * q.out).1 i j) ≤ 1 := by
      dsimp only [matBallFn] at hball0
      split_ifs at hball0 with h
      · exact h.1
      · exact (hball0 rfl).elim
    obtain ⟨a, c, k₁, hk₁, hq⟩ := elliptic_F_canon v d_Δ ht_le hΔ_ns hΔ_v h2v δ₀ hδ₀ q.out hball_q
    refine hnot a ?_
    rw [← DoubleCoset.out_eq' q]
    exact DoubleCoset.eq.mpr ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) c, hsc_Z c,
      k₁, hk₁, hq⟩
  have hW_val (a : α_v) :
      W (DoubleCoset.mk Z_δ K_v (rep a)) =
        commensIndex M₀ (Z_δ ⊓ K_v.map (MulAut.conj (rep a)).toMonoidHom) * f a := by
    let q := DoubleCoset.mk Z_δ K_v (rep a)
    have hmem : q.out ∈ DoubleCoset.doubleCoset (rep a) (Z_δ : Set _) K_v :=
      DoubleCoset.mem_doubleCoset.mpr (DoubleCoset.eq.mp (DoubleCoset.out_eq' q).symm)
    rcases DoubleCoset.mem_doubleCoset.mp hmem with ⟨z, hzZ, k₁, hk₁, hq_out⟩
    dsimp only [W, f]
    have hW_sub : φ (q.out⁻¹ * δ₀ * q.out) = φ ((rep a)⁻¹ * δ₀ * rep a) :=
      (hf_dc (DoubleCoset.eq.mpr ⟨z, hzZ, k₁, hk₁, hq_out⟩)).symm
    rw [hq_out, commensIndex_doubleCoset_eq Z_δ K_v hzZ hk₁, hmax_δ]
    congr 1
    exact hq_out ▸ hW_sub
  exact elliptic_doubleCoset_sum_eq Z_δ K_v M₀ c_Δ
    (by dsimp only [c_Δ]; split_ifs <;> simp) rep τ hτ_inv hτ_comm hτ_free hStab hrel W f hf_M hW_zero hW_val

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
