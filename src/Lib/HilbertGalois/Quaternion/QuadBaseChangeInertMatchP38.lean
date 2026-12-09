module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP02
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP21
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP27
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP37
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP12
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP33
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

namespace Lib.HilbertGalois.QBCI

section CoreIdentityEllipticW

lemma ell_e1_TO_eval {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (m s₀ : ℕ) (γ : GL (Fin 2) (New.LocField w)) (δ g₀ : GL (Fin 2) (New.LocField (w.below F)))
    (p₀ q₀ a₀ b₀ : New.LocField (w.below F))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (hirred_pq : ¬ ∃ α : New.LocField (w.below F), α ^ 2 - p₀ * α + q₀ = 0)
    (hx₀ : (⟨a₀, b₀⟩ : EllAlg p₀ q₀) ≠ 0)
    (hg₀ : g₀⁻¹ * δ * g₀ = ellToMatGL hirred_pq ⟨a₀, b₀⟩ hx₀)
    (hq₀ : Valued.v q₀ = 1) (hp₀ : Valued.v p₀ ≤ 1)
    (hirred_res : ∀ r : New.ResField (w.below F),
      r ^ 2 - New.residueOrZero p₀ * r + New.residueOrZero q₀ ≠ 0)
    (ha₀_le : Valued.v a₀ ≤ WithZero.exp (-(m : ℤ)))
    (hb₀_v : Valued.v b₀ = WithZero.exp (-((m + s₀ : ℕ) : ℤ)))
    (hδ'_nm : Valued.v (ellNm (⟨a₀, b₀⟩ : EllAlg p₀ q₀)) = WithZero.exp (-((2 * m : ℕ) : ℤ))) :
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let Z_γ := twistedCent σ_loc γ
    Summable (fun q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _) ↦
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      I_fn w m (q.out⁻¹ * γ * σ_loc q.out)) ∧
    (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      I_fn w m (q.out⁻¹ * γ * σ_loc q.out)) =
      if m % 2 = 1 then 2 * ∑ r ∈ Finset.range (m / 2 + 1), ((w.below F).q : ℂ) ^ (2 * r)
      else if s₀ = 0 then
        2 * ∑ r ∈ Finset.range (m / 2), ((w.below F).q : ℂ) ^ (2 * r) + ((w.below F).q : ℂ) ^ m
      else
        2 * ∑ r ∈ Finset.range (m / 2 + 1), ((w.below F).q : ℂ) ^ (2 * r) +
          2 * ∑ r ∈ Finset.Ico (m + 1) (m + s₀), ((w.below F).q : ℂ) ^ r +
          ((w.below F).q : ℂ) ^ (m + s₀) := by
  intro σ_loc K_w Z_γ
  have _ := ha₀_le
  let v := w.below F
  let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
  let ι_GL : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let p₀_int : New.LocInt v := ⟨p₀, hp₀⟩
  let q₀_int : New.LocInt v := ⟨q₀, hq₀.le⟩
  obtain ⟨θ_w, hθ_root, hθ_diff⟩ := hensel_inert_quad_lift hd h2 hσ hwσ hinert p₀_int q₀_int
    (fun ⟨r, hr⟩ ↦ hirred_res r hr)
  let θ' : New.LocField w := σ θ_w.1
  have hθ'_root : θ' ^ 2 - ι p₀ * θ' + ι q₀ = 0 := by
    have h := congrArg σ hθ_root
    rw [map_zero, map_add, map_sub, map_pow, map_mul, locSigma_comp_locIncl F hwσ,
      locSigma_comp_locIncl F hwσ] at h
    exact h
  have hθ_ne : θ_w.1 ≠ θ' := fun h ↦ by
    dsimp only [θ'] at h
    have : σ θ_w.1 - θ_w.1 = 0 := by rw [← h, sub_self]
    rw [this, map_zero] at hθ_diff
    exact zero_ne_one hθ_diff
  have hsum_θ : θ_w.1 + θ' = ι p₀ := by
    have hdiff : (θ_w.1 - θ') * (θ_w.1 + θ' - ι p₀) = 0 := by
      linear_combination hθ_root - hθ'_root
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hθ_ne))
  have hprod_θ : θ_w.1 * θ' = ι q₀ := by
    have heq : θ_w.1 * θ' - ι q₀ = -(θ_w.1 ^ 2 - ι p₀ * θ_w.1 + ι q₀) +
        θ_w.1 * (θ_w.1 + θ' - ι p₀) := by ring
    rw [hθ_root, hsum_θ, sub_self, mul_zero, neg_zero, add_zero] at heq
    exact sub_eq_zero.mp heq
  let α_w : New.LocField w := ι a₀ + ι b₀ * θ_w.1
  let α_w' : New.LocField w := ι a₀ + ι b₀ * θ'
  have hσα_w : σ α_w = α_w' := by
    dsimp only [α_w, α_w', θ']
    rw [map_add, map_mul, locSigma_comp_locIncl F hwσ, locSigma_comp_locIncl F hwσ]
  have hσα_w' : σ α_w' = α_w := by
    rw [← hσα_w, locSigma_involutive F hσ hwσ]
  have hα_prod : α_w * α_w' = ι (ellNm (⟨a₀, b₀⟩ : EllAlg p₀ q₀)) := by
    dsimp only [α_w, α_w', ellNm]
    simp only [map_add, map_mul, map_pow]
    calc (ι a₀ + ι b₀ * θ_w.1) * (ι a₀ + ι b₀ * θ')
        = ι a₀ ^ 2 + ι a₀ * ι b₀ * (θ_w.1 + θ') + ι b₀ ^ 2 * (θ_w.1 * θ') := by ring
      _ = ι a₀ ^ 2 + ι p₀ * ι a₀ * ι b₀ + ι q₀ * ι b₀ ^ 2 := by
          rw [hsum_θ, hprod_θ]; ring
  have hαw_v : Valued.v α_w = WithZero.exp (-(m : ℤ)) := by
    have hsq : Valued.v α_w ^ 2 = WithZero.exp (-((2 * m : ℕ) : ℤ)) := by
      calc Valued.v α_w ^ 2 = Valued.v α_w * Valued.v (σ α_w) := by rw [sq, v_locSigma F hwσ]
        _ = Valued.v (α_w * α_w') := by rw [hσα_w, map_mul]
        _ = WithZero.exp (-((2 * m : ℕ) : ℤ)) := by
            rw [hα_prod, v_locIncl_inert F hd h2 hσ hwσ hinert, hδ'_nm]
    have hne0 : Valued.v α_w ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hsq; exact WithZero.exp_ne_zero hsq.symm
    obtain ⟨ea, hea⟩ := WithZero.ne_zero_iff_exists.mp hne0
    rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
      ← WithZero.exp_nsmul, nsmul_eq_mul, WithZero.exp_inj] at hsq
    rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
      WithZero.exp_inj]
    omega
  have hαw'_v : Valued.v α_w' = WithZero.exp (-(m : ℤ)) := by
    rw [← hσα_w, v_locSigma F hwσ, hαw_v]
  have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hb₀_v; exact WithZero.exp_ne_zero hb₀_v.symm
  have hα'_ne : σ α_w' ≠ α_w' := by
    rw [hσα_w']
    intro heq
    have hsub : ι b₀ * (θ_w.1 - θ') = 0 := by dsimp only [α_w, α_w'] at heq; linear_combination heq
    rcases mul_eq_zero.mp hsub with hb | ht
    · exact hb₀_ne (ι.injective (by simpa using hb))
    · exact hθ_ne (sub_eq_zero.mp ht)
  have hα_ne0 : α_w ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hαw_v; exact WithZero.exp_ne_zero hαw_v.symm
  have hα'_ne0 : α_w' ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hαw'_v; exact WithZero.exp_ne_zero hαw'_v.symm
  let α_u : (New.LocField w)ˣ := Units.mk0 α_w hα_ne0
  let α'_u : (New.LocField w)ˣ := Units.mk0 α_w' hα'_ne0
  let Q_mat : Matrix (Fin 2) (Fin 2) (New.LocField w) := !![-θ', -θ_w.1; 1, 1]
  have hQ_det : Q_mat.det = θ_w.1 - θ' := by simp [Q_mat, Matrix.det_fin_two]; ring
  have hQ_ne : Q_mat.det ≠ 0 := by rw [hQ_det]; exact sub_ne_zero.mpr hθ_ne
  let Q : GL (Fin 2) (New.LocField w) := Matrix.GeneralLinearGroup.mk'' Q_mat (IsUnit.mk0 _ hQ_ne)
  let δ' := g₀⁻¹ * δ * g₀
  let γ' := (ι_GL g₀)⁻¹ * γ * ι_GL g₀
  have hδ'_eq : δ' = ellToMatGL hirred_pq ⟨a₀, b₀⟩ hx₀ := hg₀
  have hQ_diag : ι_GL δ' * Q = Q * diagGL2 α_u α'_u := by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    change ((ι_GL δ').1 * Q_mat) i j = (Q_mat * (diagGL2 α_u α'_u).1) i j
    have hδ1 : (ι_GL δ').1 = !![ι a₀, -ι q₀ * ι b₀; ι b₀, ι a₀ + ι p₀ * ι b₀] := by
      rw [hδ'_eq]
      refine Matrix.ext fun a b ↦ ?_
      fin_cases a <;> fin_cases b <;>
        simp [ι_GL, ellToMatGL, ellToMat, map_add, map_mul, map_neg]
    rw [hδ1]
    fin_cases i <;> fin_cases j <;>
      simp [Q_mat, diagGL2_val, α_u, α'_u, α_w, α_w', Matrix.mul_apply, Fin.sum_univ_two]
    · rw [← hprod_θ]; ring
    · rw [← hprod_θ]; ring
    · rw [← hsum_θ]; ring
    · rw [← hsum_θ]; ring
  let w₀ : GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.mk'' !![0, 1; 1, 0] (by simp [Matrix.det_fin_two])
  have hσQ : σ_loc Q = Q * w₀ := by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    change σ (Q_mat i j) = (Q_mat * w₀.1) i j
    have hσθ' : σ θ' = θ_w.1 := locSigma_involutive F hσ hwσ θ_w.1
    fin_cases i <;> fin_cases j <;>
      simp [Q_mat, w₀, θ', Matrix.mul_apply, Fin.sum_univ_two, hσθ']
  have hσ_g₀ : σ_loc (ι_GL g₀) = ι_GL g₀ := by
    apply Units.ext; exact Matrix.ext fun i j ↦ locSigma_comp_locIncl F hwσ (g₀.1 i j)
  have hnorm' : ι_GL δ' = γ' * σ_loc γ' := by
    have hσγ' : σ_loc γ' = (ι_GL g₀)⁻¹ * σ_loc γ * ι_GL g₀ := by
      dsimp only [γ']; rw [map_mul, map_mul, map_inv, hσ_g₀]
    dsimp only [δ', σ_loc]
    rw [map_mul, map_mul, map_inv, hnorm, hσγ']
    dsimp only [γ', σ_loc]; group
  have h_inv_σ : ∀ x : GL (Fin 2) (New.LocField w), σ_loc (σ_loc x) = x := fun x ↦ by
    apply Units.ext; exact Matrix.ext fun i j ↦ locSigma_involutive F hσ hwσ (x.1 i j)
  have hcomm_γ' : γ' * ι_GL δ' = ι_GL δ' * γ' := by
    have h1 : σ_loc (γ' * σ_loc γ') = σ_loc γ' * γ' := by rw [map_mul, h_inv_σ]
    have hσδ' : σ_loc (ι_GL δ') = ι_GL δ' := by
      apply Units.ext; exact Matrix.ext fun i j ↦ locSigma_comp_locIncl F hwσ (δ'.1 i j)
    rw [← hnorm'] at h1
    rw [hσδ'] at h1
    calc γ' * ι_GL δ' = γ' * (σ_loc γ' * γ') := by rw [← h1]
      _ = (γ' * σ_loc γ') * γ' := (mul_assoc _ _ _).symm
      _ = ι_GL δ' * γ' := by rw [← hnorm']
  let C := Q⁻¹ * γ' * Q
  have hC_comm : C * diagGL2 α_u α'_u = diagGL2 α_u α'_u * C := by
    have hD : Q⁻¹ * ι_GL δ' * Q = diagGL2 α_u α'_u := by
      rw [mul_assoc, hQ_diag]; group
    rw [← hD]
    calc (Q⁻¹ * γ' * Q) * (Q⁻¹ * ι_GL δ' * Q)
        = Q⁻¹ * (γ' * ι_GL δ') * Q := by group
      _ = Q⁻¹ * (ι_GL δ' * γ') * Q := by rw [hcomm_γ']
      _ = (Q⁻¹ * ι_GL δ' * Q) * (Q⁻¹ * γ' * Q) := by group
  have hα_ne_u : α_u ≠ α'_u := fun h ↦ hα'_ne (by
    have h1 := congrArg Units.val h
    change α_w = α_w' at h1
    rw [hσα_w']; exact h1)
  have hC_diag : C ∈ diagSubgroup (New.LocField w) := by
    rw [← centralizer_diagGL2 hα_ne_u]
    simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    exact hC_comm.symm
  obtain ⟨γ₁, γ₂, hC_eq⟩ := (diagSubgroup_eq_range C).mp hC_diag
  have hw₀_inv : w₀⁻¹ = w₀ := (eq_inv_of_mul_eq_one_left (by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [w₀, Matrix.mul_apply, Fin.sum_univ_two])).symm
  have hnorm_C : diagGL2 α_u α'_u = C * (w₀⁻¹ * σ_loc C * w₀) := by
    have h1 : Q⁻¹ * ι_GL δ' * Q = diagGL2 α_u α'_u := by
      rw [mul_assoc, hQ_diag]; group
    rw [← h1, hnorm']
    have hγ'_eq : γ' = Q * C * Q⁻¹ := by dsimp only [C]; group
    calc Q⁻¹ * (γ' * σ_loc γ') * Q
        = (Q⁻¹ * γ' * Q) * (Q⁻¹ * σ_loc γ' * Q) := by group
      _ = C * (Q⁻¹ * σ_loc (Q * C * Q⁻¹) * Q) := by rw [← hγ'_eq]
      _ = C * (Q⁻¹ * (σ_loc Q * σ_loc C * (σ_loc Q)⁻¹) * Q) := by
          rw [map_mul, map_mul, map_inv]
      _ = C * (w₀⁻¹ * σ_loc C * w₀) := by
          rw [hσQ]
          calc C * (Q⁻¹ * (Q * w₀ * σ_loc C * (Q * w₀)⁻¹) * Q)
              = C * (w₀ * σ_loc C * w₀⁻¹) := by group
            _ = C * (w₀⁻¹ * σ_loc C * w₀) := by rw [hw₀_inv]
  have hα'_rel : γ₂ * Units.map σ.toMonoidHom γ₁ = α'_u := by
    have hmat := congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.1 1 1) hnorm_C
    rw [hC_eq, map_diagGL2] at hmat
    have hwσ_mat : (w₀⁻¹ * diagGL2 (Units.map σ.toMonoidHom γ₁) (Units.map σ.toMonoidHom γ₂) * w₀).1 =
        (diagGL2 (Units.map σ.toMonoidHom γ₂) (Units.map σ.toMonoidHom γ₁)).1 := by
      rw [hw₀_inv]
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [w₀, diagGL2_val, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
    have hmat2 : α'_u.1 = γ₂.1 * (Units.map σ.toMonoidHom γ₁).1 := by
      rw [← show (diagGL2 α_u α'_u).1 1 1 = α'_u.1 from by simp [diagGL2_val]]
      rw [hmat, Units.val_mul, hwσ_mat]
      simp [diagGL2_val, Matrix.mul_apply, Fin.sum_univ_two]
    exact Units.ext hmat2.symm
  let G₀ : GL (Fin 2) (New.LocField w) := Q * diagGL2 γ₁ 1
  let γ'' : GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.mk'' !![0, 1; α'_u.1, 0] (by simp [Matrix.det_fin_two])
  have hγ''_eq : G₀⁻¹ * γ' * σ_loc G₀ = γ'' := by
    have hγ'_eq : γ' = Q * diagGL2 γ₁ γ₂ * Q⁻¹ := by rw [← hC_eq]; dsimp only [C]; group
    have hinv_G0 : G₀⁻¹ = diagGL2 γ₁⁻¹ 1 * Q⁻¹ := by
      dsimp only [G₀]; rw [mul_inv_rev, diagGL2_inv, inv_one]
    have hσ_G0 : σ_loc G₀ = Q * w₀ * diagGL2 (Units.map σ.toMonoidHom γ₁) 1 := by
      dsimp only [G₀]; rw [map_mul, hσQ, map_diagGL2, map_one]
    rw [hinv_G0, hγ'_eq, hσ_G0]
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    have hsimp : (diagGL2 γ₁⁻¹ 1 * Q⁻¹ * (Q * diagGL2 γ₁ γ₂ * Q⁻¹) *
        (Q * w₀ * diagGL2 (Units.map σ.toMonoidHom γ₁) 1)) =
        diagGL2 1 γ₂ * w₀ * diagGL2 (Units.map σ.toMonoidHom γ₁) 1 := by
      calc (diagGL2 γ₁⁻¹ 1 * Q⁻¹ * (Q * diagGL2 γ₁ γ₂ * Q⁻¹) *
            (Q * w₀ * diagGL2 (Units.map σ.toMonoidHom γ₁) 1))
          = (diagGL2 γ₁⁻¹ 1 * diagGL2 γ₁ γ₂) * w₀ * diagGL2 (Units.map σ.toMonoidHom γ₁) 1 := by group
        _ = diagGL2 1 γ₂ * w₀ * diagGL2 (Units.map σ.toMonoidHom γ₁) 1 := by
            rw [diagGL2_mul, inv_mul_cancel, one_mul]
    rw [hsimp]
    have hαγ : γ₂.1 * (σ γ₁.1) = α'_u.1 := congrArg Units.val hα'_rel
    fin_cases i <;> fin_cases j <;>
      simp [diagGL2_val, w₀, γ'', Matrix.mul_apply, Fin.sum_univ_two, hαγ]
  have hZγ_comm : ∀ a ∈ Z_γ, ∀ b ∈ Z_γ, a * b = b * a := by
    have hZ_eq := Z_gamma_eq_map F hd h2 hσ hwσ γ δ hreg hnorm
    intro a ha b hb
    dsimp only [Z_γ, twistedCent] at ha hb
    rw [hZ_eq, Subgroup.mem_map] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    rw [← map_mul, ← map_mul]; congr 1
    exact commute_of_commute_regular δ a' b' hreg ((Subgroup.mem_centralizer_iff.mp ha') δ rfl).symm
      ((Subgroup.mem_centralizer_iff.mp hb') δ rfl).symm
  have hZγ'_comm : ∀ a ∈ twistedCent σ_loc γ', ∀ b ∈ twistedCent σ_loc γ', a * b = b * a := by
    have hc1 := conj_TO_general hwσ γ (ι_GL g₀) hZγ_comm (I_fn w m) (fun _ hu _ hk g ↦ I_fn_biInv w m hu hk g)
    intro a ha b hb
    have hZ'_eq : twistedCent σ_loc γ' = Z_γ.map (MulAut.conj (ι_GL g₀)⁻¹).toMonoidHom := by
      ext x
      simp only [twistedCent, Z_γ, Subgroup.mem_mk, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, inv_inv]
      constructor
      · intro hx
        refine ⟨ι_GL g₀ * x * (ι_GL g₀)⁻¹, ?_, by group⟩
        change (ι_GL g₀ * x * (ι_GL g₀)⁻¹) * γ * (σ_loc (ι_GL g₀ * x * (ι_GL g₀)⁻¹))⁻¹ = γ
        rw [map_mul, map_mul, map_inv, hσ_g₀]
        have hx' : x * ((ι_GL g₀)⁻¹ * γ * ι_GL g₀) * (σ_loc x)⁻¹ = (ι_GL g₀)⁻¹ * γ * ι_GL g₀ := hx
        calc ι_GL g₀ * x * (ι_GL g₀)⁻¹ * γ * (ι_GL g₀ * σ_loc x * (ι_GL g₀)⁻¹)⁻¹
            = ι_GL g₀ * (x * ((ι_GL g₀)⁻¹ * γ * ι_GL g₀) * (σ_loc x)⁻¹) * (ι_GL g₀)⁻¹ := by group
          _ = ι_GL g₀ * ((ι_GL g₀)⁻¹ * γ * ι_GL g₀) * (ι_GL g₀)⁻¹ := by rw [hx']
          _ = γ := by group
      · rintro ⟨y, hy, rfl⟩
        change ((ι_GL g₀)⁻¹ * y * ι_GL g₀) * γ' * (σ_loc ((ι_GL g₀)⁻¹ * y * ι_GL g₀))⁻¹ = γ'
        rw [map_mul, map_mul, map_inv, hσ_g₀]
        have hy' : y * γ * (σ_loc y)⁻¹ = γ := hy
        calc (ι_GL g₀)⁻¹ * y * ι_GL g₀ * γ' * ((ι_GL g₀)⁻¹ * σ_loc y * ι_GL g₀)⁻¹
            = (ι_GL g₀)⁻¹ * (y * γ * (σ_loc y)⁻¹) * ι_GL g₀ := by simp [γ']; group
          _ = γ' := by rw [hy']
    rw [hZ'_eq, Subgroup.mem_map] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    rw [← map_mul, hZγ_comm a' ha' b' hb', map_mul]
  let ϖ_w : (New.LocField w)ˣ := Units.map ι.toMonoidHom (New.uniformizer v)
  let Λ₀ : Subgroup (GL (Fin 2) (New.LocField w)) :=
    Subgroup.zpowers (Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ_w)
  let Z'' := twistedCent σ_loc γ''
  let U'' := Z'' ⊓ K_w
  have hprops := twistedCent_e1_props hd h2 hσ hwσ hinert α'_u hα'_ne
  let f (g : GL (Fin 2) (New.LocField w)) : ℂ := I_fn w m (g⁻¹ * γ'' * σ_loc g)
  have hf_inv : ∀ a b : GL (Fin 2) (New.LocField w),
      DoubleCoset.mk Z'' K_w a = DoubleCoset.mk Z'' K_w b → f a = f b := fun a b hab ↦ by
    obtain ⟨z, hz, k, hk, rfl⟩ := DoubleCoset.eq.mp hab
    have hσk : σ_loc k ∈ K_w := by
      rw [mem_intGL_iff_det_fin2] at hk ⊢
      refine ⟨fun i j ↦ ?_, ?_⟩
      · change Valued.v (σ (k.1 i j)) ≤ 1; rw [v_locSigma F hwσ]; exact hk.1 i j
      · have hd1 : (σ_loc k).1.det = σ k.1.det := by simp [σ_loc, σ, Matrix.det_fin_two]
        rw [hd1, v_locSigma F hwσ]; exact hk.2
    have hz' : z⁻¹ * γ'' * σ_loc z = γ'' := by
      have h1 : z * γ'' * (σ_loc z)⁻¹ = γ'' := hz
      calc z⁻¹ * γ'' * σ_loc z = z⁻¹ * (z * γ'' * (σ_loc z)⁻¹) * σ_loc z := by rw [h1]
        _ = γ'' := by group
    have heq : (z * a * k)⁻¹ * γ'' * σ_loc (z * a * k) =
        k⁻¹ * (a⁻¹ * γ'' * σ_loc a) * σ_loc k := by
      rw [map_mul, map_mul]; calc _ = k⁻¹ * (a⁻¹ * (z⁻¹ * γ'' * σ_loc z) * σ_loc a) * σ_loc k := by group
        _ = k⁻¹ * (a⁻¹ * γ'' * σ_loc a) * σ_loc k := by rw [hz']
    dsimp only [f]
    rw [heq, I_fn_biInv w m (K_w.inv_mem hk) hσk]
  have heval := ell_e1_diag_sum_eval hd h2 hσ hwσ hinert m s₀ α'_u hαw'_v a₀ b₀ θ_w hθ_diff hb₀_v rfl
  have hTO_eq : (∑' q : DoubleCoset.Quotient (Z'' : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z'') (Z'' ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      f q.out) =
      ∑' x : DoubleCoset.Quotient (Λ₀ : Set _) (K_w : Set _), f x.out :=
    tsum_doubleCoset_commensIndex_eq Z'' K_w U'' Λ₀ hprops.2.1 hprops.2.2.1
      inf_le_left hprops.2.2.2.1 hprops.2.2.2.2.1 hprops.2.2.2.2.2.1 hprops.2.2.2.2.2.2.1
      hprops.2.2.2.2.2.2.2 (New.isOpen_localIntGL (n := Fin 2) w)
      (New.isCompact_localIntGL (n := Fin 2) w) f hf_inv heval.1
  have hsumm'' : Summable (fun q : DoubleCoset.Quotient (Z'' : Set _) (K_w : Set _) ↦
      commensIndex (maxCompactSubgroup Z'') (Z'' ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      I_fn w m (q.out⁻¹ * γ'' * σ_loc q.out)) :=
    summable_of_doubleCoset_finite Z'' Λ₀ K_w hprops.2.2.2.2.2.1 f hf_inv heval.1
  have hconj2 := conj_TO_general hwσ γ' G₀ hZγ'_comm (I_fn w m) (fun _ hu _ hk g ↦ I_fn_biInv w m hu hk g)
  dsimp only at hconj2
  rw [show G₀⁻¹ * γ' * (Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)) G₀ = γ'' from hγ''_eq] at hconj2
  have hsumm' : Summable (fun q : DoubleCoset.Quotient (twistedCent σ_loc γ' : Set _) (K_w : Set _) ↦
      commensIndex (maxCompactSubgroup (twistedCent σ_loc γ'))
        (twistedCent σ_loc γ' ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      I_fn w m (q.out⁻¹ * γ' * σ_loc q.out)) := hconj2.1 hsumm''
  refine ⟨conj_TO_summable F hd h2 hσ hwσ γ δ hreg hnorm g₀ (I_fn w m)
    (fun _ hu _ hk g ↦ I_fn_biInv w m hu hk g) hsumm', ?_⟩
  have hconj1 := conj_TO_eq F hd h2 hσ hwσ γ δ hreg hnorm g₀ (I_fn w m)
    (fun _ hu _ hk g ↦ I_fn_biInv w m hu hk g)
  exact hconj1.symm.trans (hconj2.2.symm.trans (hTO_eq.trans heval.2))

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
