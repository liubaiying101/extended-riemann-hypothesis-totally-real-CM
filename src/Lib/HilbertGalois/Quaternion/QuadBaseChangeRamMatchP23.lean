module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP18
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP15
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP22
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

section RecurrenceAndShift
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma shiftOp_iter_step_orbital {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k : ℕ)
    (hbase : ∀ (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F))),
      ((δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
        4 * (δ.det : New.LocField (w.below F))) →
      (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
        γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ) →
      let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
      let K_w := New.localIntGL (Fin 2) w
      let K_v := New.localIntGL (Fin 2) (w.below F)
      let I_v := localIwahori (w.below F)
      let Z_γ : Subgroup (GL (Fin 2) (New.LocField w)) :=
        { carrier := {g | g * γ * (σ_loc g)⁻¹ = γ}, one_mem' := by simp
          mul_mem' := fun {a b} ha hb ↦ by
            change (a * b) * γ * (σ_loc (a * b))⁻¹ = γ
            calc (a * b) * γ * (σ_loc (a * b))⁻¹ = a * (b * γ * (σ_loc b)⁻¹) * (σ_loc a)⁻¹ := by rw [map_mul, mul_inv_rev]; group
              _ = a * γ * (σ_loc a)⁻¹ := by rw [hb]
              _ = γ := ha
          inv_mem' := fun {a} ha ↦ by
            change a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = γ
            calc a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = a⁻¹ * (a * γ * (σ_loc a)⁻¹) * σ_loc a := by rw [map_inv, inv_inv, ha]
              _ = γ := by group }
      let Z_δ : Subgroup (GL (Fin 2) (New.LocField (w.below F))) := Subgroup.centralizer {δ}
      (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
        commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        matBallFn w k (q.out⁻¹ * γ * σ_loc q.out)) =
      2 * (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        matBallFn (w.below F) k (q.out⁻¹ * δ * q.out)) +
      (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
        iwahoriPsi F d w hwσ k (p.out⁻¹ * δ * p.out))) :
    ∀ (j : ℕ) (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F))),
      ((δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
        4 * (δ.det : New.LocField (w.below F))) →
      (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
        γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ) →
      let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
      let K_w := New.localIntGL (Fin 2) w
      let K_v := New.localIntGL (Fin 2) (w.below F)
      let I_v := localIwahori (w.below F)
      let Z_γ : Subgroup (GL (Fin 2) (New.LocField w)) :=
        { carrier := {g | g * γ * (σ_loc g)⁻¹ = γ}, one_mem' := by simp
          mul_mem' := fun {a b} ha hb ↦ by
            change (a * b) * γ * (σ_loc (a * b))⁻¹ = γ
            calc (a * b) * γ * (σ_loc (a * b))⁻¹ = a * (b * γ * (σ_loc b)⁻¹) * (σ_loc a)⁻¹ := by rw [map_mul, mul_inv_rev]; group
              _ = a * γ * (σ_loc a)⁻¹ := by rw [hb]
              _ = γ := ha
          inv_mem' := fun {a} ha ↦ by
            change a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = γ
            calc a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = a⁻¹ * (a * γ * (σ_loc a)⁻¹) * σ_loc a := by rw [map_inv, inv_inv, ha]
              _ = γ := by group }
      let Z_δ : Subgroup (GL (Fin 2) (New.LocField (w.below F))) := Subgroup.centralizer {δ}
      let c_I := localQuadCharVal F d w hwσ (New.uniformizer (w.below F) : New.LocField (w.below F))
      (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
        commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        ((shiftOp w 1)^[j] (matBallFn w k)) (q.out⁻¹ * γ * σ_loc q.out)) =
      2 * (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        ((shiftOp (w.below F) 1)^[j] (matBallFn (w.below F) k)) (q.out⁻¹ * δ * q.out)) +
      (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
        ((shiftOp (w.below F) c_I)^[j] (iwahoriPsi F d w hwσ k)) (p.out⁻¹ * δ * p.out)) := by
  intro j
  induction j with
  | zero => exact hbase
  | succ j ih =>
    intro γ δ hreg hnorm
    obtain ⟨ϖ_N, hϖv, hϖη, -, hreg', hnorm'⟩ :=
      scalar_shift_preserves_reg_norm hd hd8 hσ w hwσ hram γ δ hreg hnorm
    let v := w.below F
    let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
      Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let K_v := New.localIntGL (Fin 2) v
    let I_v := localIwahori v
    let s_w : GL (Fin 2) (New.LocField w) := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer w)
    let s_N : GL (Fin 2) (New.LocField v) := Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_N
    let γ' := s_w⁻¹ * γ
    let δ' := s_N⁻¹ * δ
    let Z_γ : Subgroup (GL (Fin 2) (New.LocField w)) :=
      { carrier := {g | g * γ * (σ_loc g)⁻¹ = γ}, one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change (a * b) * γ * (σ_loc (a * b))⁻¹ = γ
          calc (a * b) * γ * (σ_loc (a * b))⁻¹ = a * (b * γ * (σ_loc b)⁻¹) * (σ_loc a)⁻¹ := by rw [map_mul, mul_inv_rev]; group
            _ = a * γ * (σ_loc a)⁻¹ := by rw [hb]
            _ = γ := ha
        inv_mem' := fun {a} ha ↦ by
          change a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = γ
          calc a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = a⁻¹ * (a * γ * (σ_loc a)⁻¹) * σ_loc a := by rw [map_inv, inv_inv, ha]
            _ = γ := by group }
    let Z_γ' : Subgroup (GL (Fin 2) (New.LocField w)) :=
      { carrier := {g | g * γ' * (σ_loc g)⁻¹ = γ'}, one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change (a * b) * γ' * (σ_loc (a * b))⁻¹ = γ'
          calc (a * b) * γ' * (σ_loc (a * b))⁻¹ = a * (b * γ' * (σ_loc b)⁻¹) * (σ_loc a)⁻¹ := by rw [map_mul, mul_inv_rev]; group
            _ = a * γ' * (σ_loc a)⁻¹ := by rw [hb]
            _ = γ' := ha
        inv_mem' := fun {a} ha ↦ by
          change a⁻¹ * γ' * (σ_loc a⁻¹)⁻¹ = γ'
          calc a⁻¹ * γ' * (σ_loc a⁻¹)⁻¹ = a⁻¹ * (a * γ' * (σ_loc a)⁻¹) * σ_loc a := by rw [map_inv, inv_inv, ha]
            _ = γ' := by group }
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ}
    let Z_δ' : Subgroup (GL (Fin 2) (New.LocField v)) := Subgroup.centralizer {δ'}
    have hZγ_eq : Z_γ' = Z_γ := by
      ext g
      have hcomm : g * s_w⁻¹ = s_w⁻¹ * g := by
        have h := scalar_comm_gl w (New.uniformizer w) g⁻¹
        calc g * s_w⁻¹ = (s_w * g⁻¹)⁻¹ := by group
          _ = (g⁻¹ * s_w)⁻¹ := by rw [h]
          _ = s_w⁻¹ * g := by group
      change g * (s_w⁻¹ * γ) * (σ_loc g)⁻¹ = s_w⁻¹ * γ ↔ g * γ * (σ_loc g)⁻¹ = γ
      rw [← mul_assoc, hcomm, mul_assoc s_w⁻¹, mul_assoc s_w⁻¹]
      exact ⟨fun h ↦ mul_left_cancel h, fun h ↦ congrArg (s_w⁻¹ * ·) h⟩
    have hZδ_eq : Z_δ' = Z_δ := by
      ext g
      have hcomm : g * s_N⁻¹ = s_N⁻¹ * g := by
        have h := scalar_comm_gl v ϖ_N g⁻¹
        calc g * s_N⁻¹ = (s_N * g⁻¹)⁻¹ := by group
          _ = (g⁻¹ * s_N)⁻¹ := by rw [h]
          _ = s_N⁻¹ * g := by group
      simp only [Z_δ, Z_δ', Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
      constructor <;> intro h
      · have h' : (s_N⁻¹ * δ) * g = g * (s_N⁻¹ * δ) := h
        rw [← mul_assoc, hcomm, mul_assoc s_N⁻¹, mul_assoc s_N⁻¹] at h'
        exact mul_left_cancel h'
      · calc (s_N⁻¹ * δ) * g = s_N⁻¹ * (δ * g) := by group
          _ = s_N⁻¹ * (g * δ) := by rw [h]
          _ = g * (s_N⁻¹ * δ) := by rw [← mul_assoc, ← hcomm, mul_assoc]
    have ih_eq := ih γ' δ' hreg' hnorm'
    have hsum_congr_w : ∀ (Z₁ Z₂ K : Subgroup (GL (Fin 2) (New.LocField w))), Z₁ = Z₂ →
        ∀ f : GL (Fin 2) (New.LocField w) → ℂ,
        (∑' q : DoubleCoset.Quotient (Z₁ : Set _) (K : Set _),
          commensIndex (maxCompactSubgroup Z₁) (Z₁ ⊓ K.map (MulAut.conj q.out).toMonoidHom) * f q.out) =
        ∑' q : DoubleCoset.Quotient (Z₂ : Set _) (K : Set _),
          commensIndex (maxCompactSubgroup Z₂) (Z₂ ⊓ K.map (MulAut.conj q.out).toMonoidHom) * f q.out := by
      intro Z₁ Z₂ K hZ f; subst hZ; rfl
    have hTO_eq :
        (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
          commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
          (shiftOp w 1 ((shiftOp w 1)^[j] (matBallFn w k))) (q.out⁻¹ * γ * σ_loc q.out)) =
        ∑' q : DoubleCoset.Quotient (Z_γ' : Set _) (K_w : Set _),
          commensIndex (maxCompactSubgroup Z_γ') (Z_γ' ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
          ((shiftOp w 1)^[j] (matBallFn w k)) (q.out⁻¹ * γ' * σ_loc q.out) := by
      rw [hsum_congr_w Z_γ Z_γ' K_w hZγ_eq.symm
        (fun x ↦ (shiftOp w 1 ((shiftOp w 1)^[j] (matBallFn w k))) (x⁻¹ * γ * σ_loc x))]
      refine tsum_congr fun q ↦ ?_
      have hcomm : q.out⁻¹ * s_w⁻¹ = s_w⁻¹ * q.out⁻¹ := by
        have h := scalar_comm_gl w (New.uniformizer w) q.out
        calc q.out⁻¹ * s_w⁻¹ = (s_w * q.out)⁻¹ := by group
          _ = (q.out * s_w)⁻¹ := by rw [h]
          _ = s_w⁻¹ * q.out⁻¹ := by group
      simp only [shiftOp, one_mul]
      rw [show q.out⁻¹ * (s_w⁻¹ * γ) * σ_loc q.out = s_w⁻¹ * (q.out⁻¹ * γ * σ_loc q.out) by
        calc q.out⁻¹ * (s_w⁻¹ * γ) * σ_loc q.out = (q.out⁻¹ * s_w⁻¹) * γ * σ_loc q.out := by group
          _ = (s_w⁻¹ * q.out⁻¹) * γ * σ_loc q.out := by rw [hcomm]
          _ = s_w⁻¹ * (q.out⁻¹ * γ * σ_loc q.out) := by group]
    let u₀ : (New.LocField v)ˣ := ϖ_N * (New.uniformizer v)⁻¹
    have hu₀_v : Valued.v (u₀ : New.LocField v) = 1 := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hϖv, New.v_uniformizer v,
        mul_inv_cancel₀ WithZero.exp_ne_zero]
    have hu₀_η : localQuadChar F d w hwσ u₀ =
        localQuadChar F d w hwσ (New.uniformizer v) := by
      rw [show u₀ = ϖ_N * (New.uniformizer v)⁻¹ from rfl, localQuadChar_mul hd hd8 hσ w hwσ hram,
        hϖη, one_mul, localQuadChar_inv hd hd8 hσ w hwσ hram]
    let s_u₀ : GL (Fin 2) (New.LocField v) := Matrix.GeneralLinearGroup.scalar (Fin 2) u₀
    have hs_u₀_I : s_u₀ ∈ I_v := (mem_localIwahori_iff v s_u₀).mpr
      ⟨(mem_localIntGL_iff_det v s_u₀).mpr ⟨fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [s_u₀, Matrix.GeneralLinearGroup.scalar, hu₀_v],
        by change Valued.v (s_u₀.1.det) = 1
           simp [s_u₀, Matrix.GeneralLinearGroup.scalar, hu₀_v]⟩,
       by simp [s_u₀, Matrix.GeneralLinearGroup.scalar]⟩
    have hs_u₀_K : s_u₀ ∈ K_v := localIwahori_le_localIntGL v hs_u₀_I
    have hscalar_inv : ∀ (x : (New.LocField v)ˣ),
        (Matrix.GeneralLinearGroup.scalar (Fin 2) x)⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin 2) x⁻¹ :=
      fun x ↦ inv_eq_of_mul_eq_one_right (Units.ext (by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.GeneralLinearGroup.scalar]))
    have hs_N_eq : s_N⁻¹ = s_u₀⁻¹ * (Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ := by
      have hu₀_inv : ϖ_N⁻¹ = u₀⁻¹ * (New.uniformizer v)⁻¹ := by
        apply Units.ext
        simp only [Units.val_inv_eq_inv_val, Units.val_mul, u₀]
        field_simp [ϖ_N.ne_zero, (New.uniformizer v).ne_zero]
      dsimp only [s_N, s_u₀]
      rw [hscalar_inv ϖ_N, hscalar_inv u₀, hscalar_inv (New.uniformizer v), hu₀_inv, map_mul]
    have hsum_congr_Z : ∀ (Z₁ Z₂ K : Subgroup (GL (Fin 2) (New.LocField v))), Z₁ = Z₂ →
        ∀ f : GL (Fin 2) (New.LocField v) → ℂ,
        (∑' q : DoubleCoset.Quotient (Z₁ : Set _) (K : Set _),
          commensIndex (maxCompactSubgroup Z₁) (Z₁ ⊓ K.map (MulAut.conj q.out).toMonoidHom) * f q.out) =
        ∑' q : DoubleCoset.Quotient (Z₂ : Set _) (K : Set _),
          commensIndex (maxCompactSubgroup Z₂) (Z₂ ⊓ K.map (MulAut.conj q.out).toMonoidHom) * f q.out := by
      intro Z₁ Z₂ K hZ f; subst hZ; rfl
    have hOK_eq :
        (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
          commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
          (shiftOp v 1 ((shiftOp v 1)^[j] (matBallFn v k))) (q.out⁻¹ * δ * q.out)) =
        ∑' q : DoubleCoset.Quotient (Z_δ' : Set _) (K_v : Set _),
          commensIndex (maxCompactSubgroup Z_δ') (Z_δ' ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
          ((shiftOp v 1)^[j] (matBallFn v k)) (q.out⁻¹ * δ' * q.out) := by
      rw [hsum_congr_Z Z_δ Z_δ' K_v hZδ_eq.symm
        (fun x ↦ (shiftOp v 1 ((shiftOp v 1)^[j] (matBallFn v k))) (x⁻¹ * δ * x))]
      refine tsum_congr fun q ↦ ?_
      have hcomm : q.out⁻¹ * s_N⁻¹ = s_N⁻¹ * q.out⁻¹ := by
        have h := scalar_comm_gl v ϖ_N q.out
        calc q.out⁻¹ * s_N⁻¹ = (s_N * q.out)⁻¹ := by group
          _ = (q.out * s_N)⁻¹ := by rw [h]
          _ = s_N⁻¹ * q.out⁻¹ := by group
      have hsN_conj : q.out⁻¹ * (s_N⁻¹ * δ) * q.out =
          s_u₀⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ * (q.out⁻¹ * δ * q.out)) := by
        calc q.out⁻¹ * (s_N⁻¹ * δ) * q.out = (q.out⁻¹ * s_N⁻¹) * δ * q.out := by group
          _ = (s_N⁻¹ * q.out⁻¹) * δ * q.out := by rw [hcomm]
          _ = s_N⁻¹ * (q.out⁻¹ * δ * q.out) := by group
          _ = s_u₀⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ *
                (q.out⁻¹ * δ * q.out)) := by rw [hs_N_eq, mul_assoc]
      simp only [shiftOp, one_mul]
      rw [hsN_conj, shiftOp_spherical_left_K v (matBallFn v k) (fun _ _ hk₁ ↦ matBallFn_left_K v k hk₁)
        j (K_v.inv_mem hs_u₀_K)]
    have hOI_eq :
        (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
          commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
          (shiftOp v (localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v))
            ((shiftOp v (localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v)))^[j]
              (iwahoriPsi F d w hwσ k))) (p.out⁻¹ * δ * p.out)) =
        ∑' p : DoubleCoset.Quotient (Z_δ' : Set _) (I_v : Set _),
          commensIndex (maxCompactSubgroup Z_δ') (Z_δ' ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
          ((shiftOp v (localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v)))^[j]
            (iwahoriPsi F d w hwσ k)) (p.out⁻¹ * δ' * p.out) := by
      rw [hsum_congr_Z Z_δ Z_δ' I_v hZδ_eq.symm
        (fun x ↦ (shiftOp v (localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v))
          ((shiftOp v (localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v)))^[j]
            (iwahoriPsi F d w hwσ k))) (x⁻¹ * δ * x))]
      refine tsum_congr fun p ↦ ?_
      have hcomm : p.out⁻¹ * s_N⁻¹ = s_N⁻¹ * p.out⁻¹ := by
        have h := scalar_comm_gl v ϖ_N p.out
        calc p.out⁻¹ * s_N⁻¹ = (s_N * p.out)⁻¹ := by group
          _ = (p.out * s_N)⁻¹ := by rw [h]
          _ = s_N⁻¹ * p.out⁻¹ := by group
      have hsN_conj : p.out⁻¹ * (s_N⁻¹ * δ) * p.out =
          s_u₀⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ * (p.out⁻¹ * δ * p.out)) := by
        calc p.out⁻¹ * (s_N⁻¹ * δ) * p.out = (p.out⁻¹ * s_N⁻¹) * δ * p.out := by group
          _ = (s_N⁻¹ * p.out⁻¹) * δ * p.out := by rw [hcomm]
          _ = s_N⁻¹ * (p.out⁻¹ * δ * p.out) := by group
          _ = s_u₀⁻¹ * ((Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v))⁻¹ *
                (p.out⁻¹ * δ * p.out)) := by rw [hs_N_eq, mul_assoc]
      have hψ_left : ∀ u g, u ∈ I_v →
          iwahoriPsi F d w hwσ k (u * g) = localQuadCharVal F d w hwσ (u.1 0 0) * iwahoriPsi F d w hwσ k g :=
        fun u g hu ↦ ((iwahoriPsi_biEquiv_support hd hd8 hσ w hwσ hram k).1 u g hu).1
      have hsu_diag : localQuadCharVal F d w hwσ ((s_u₀⁻¹).1 0 0) =
          localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v) := by
        have hs00 : (s_u₀⁻¹).1 0 0 = (u₀ : New.LocField v)⁻¹ := by
          dsimp only [s_u₀]; rw [hscalar_inv u₀]; simp [Matrix.GeneralLinearGroup.scalar]
        rw [hs00, localQuadCharVal_inv hd hd8 hσ w hwσ hram]
        simp only [localQuadCharVal, u₀.ne_zero, (New.uniformizer v).ne_zero, ↓reduceDIte]
        simpa only [Units.mk0_val] using hu₀_η
      simp only [shiftOp]
      rw [hsN_conj, shiftOp_iwahori_left_equiv hd hd8 hσ w hwσ _ _ hψ_left j (I_v.inv_mem hs_u₀_I),
        hsu_diag]
    change
      (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
        commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        ((shiftOp w 1)^[j + 1] (matBallFn w k)) (q.out⁻¹ * γ * σ_loc q.out)) =
      2 * (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        ((shiftOp v 1)^[j + 1] (matBallFn v k)) (q.out⁻¹ * δ * q.out)) +
      (∑' p : DoubleCoset.Quotient (Z_δ : Set _) (I_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ I_v.map (MulAut.conj p.out).toMonoidHom) *
        ((shiftOp v (localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v)))^[j + 1]
          (iwahoriPsi F d w hwσ k)) (p.out⁻¹ * δ * p.out))
    simp only [Function.iterate_succ']
    dsimp only [Function.comp]
    rw [hTO_eq, hOK_eq, hOI_eq]
    exact ih_eq

end RecurrenceAndShift

end Lib.HilbertGalois.QBCR
