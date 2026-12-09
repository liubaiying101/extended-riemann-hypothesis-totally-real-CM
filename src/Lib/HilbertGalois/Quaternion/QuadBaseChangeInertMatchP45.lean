module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP02
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP05
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP44
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP10
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP19
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP22
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP38
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityEllipticW

lemma core_elliptic {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (m : ℕ) (γ : GL (Fin 2) (New.LocField w))
    (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (hirred : ¬ ∃ α : New.LocField (w.below F),
      α ^ 2 - (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace * α +
        (δ.det : New.LocField (w.below F)) = 0) :
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let K_v := New.localIntGL (Fin 2) (w.below F)
    let Z_γ := twistedCent σ_loc γ
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField (w.below F))) := Subgroup.centralizer {δ}
    Summable (fun q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _) ↦
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      I_fn w m (q.out⁻¹ * γ * σ_loc q.out)) ∧
    Summable (fun q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _) ↦
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      J_fn (w.below F) m (q.out⁻¹ * δ * q.out)) ∧
    (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      I_fn w m (q.out⁻¹ * γ * σ_loc q.out)) =
    (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      J_fn (w.below F) m (q.out⁻¹ * δ * q.out)) := by
  intro σ_loc K_w K_v Z_γ Z_δ
  let v := w.below F
  by_cases hdet_eq : Valued.v δ.1.det = WithZero.exp (-((2 * m : ℕ) : ℤ))
  swap
  · exact core_det_guard hd h2 hσ hwσ hinert m γ δ hnorm hdet_eq
  obtain ⟨e_ram, η, he_ram, hη_im, hη_nm, hη_tr, hnorm_η, hirred_res⟩ :=
    exists_ell_int_basis v hreg hirred
  obtain ⟨g₀, hg₀, _⟩ := ell_conj_basis_mat v δ hirred η hη_im
  obtain ⟨s₀, hb₀_v, hO_summ, hO_eq⟩ :=
    ell_O_eval v m δ hreg hirred hdet_eq e_ram η he_ram hη_im hη_nm hη_tr hnorm_η
  let p₀ := ellTr η
  let q₀ := ellNm η
  let a₀ : New.LocField v := -η.re * η.im⁻¹
  let b₀ : New.LocField v := η.im⁻¹
  have hirred_pq : ¬ ∃ α : New.LocField v, α ^ 2 - p₀ * α + q₀ = 0 := by
    rintro ⟨α, hα⟩
    let x : EllAlg p₀ q₀ := ⟨-α, 1⟩
    have hbx : ellBasisMap _ _ η x ≠ 0 := fun h0 ↦
      hη_im (by have him := congrArg EllAlg.im h0; simp [ellBasisMap, x] at him; exact him)
    have hnm : ellNm (ellBasisMap _ _ η x) = 0 := by
      rw [ellBasisMap_nm]; change (-α) ^ 2 + p₀ * (-α) * 1 + q₀ * 1 ^ 2 = 0; linear_combination hα
    exact ellNm_ne_zero hirred hbx hnm
  have hnorm_pq (x : EllAlg p₀ q₀) :
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2)
        ((if e_ram = 1 then 1 else WithZero.exp (-1)) * Valued.v x.im ^ 2) := by
    rw [← ellBasisMap_nm η x]
    exact hnorm_η x.re x.im
  let x₀ : EllAlg p₀ q₀ := ⟨a₀, b₀⟩
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ inv_ne_zero hη_im (congrArg EllAlg.im h0)
  let δ' := g₀⁻¹ * δ * g₀
  have hδ'_nm : Valued.v (ellNm x₀) = WithZero.exp (-((2 * m : ℕ) : ℤ)) := by
    have hdet' : δ'.1.det = δ.1.det := by
      dsimp only [δ']
      rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, det_val_inv_GL,
        mul_right_comm, inv_mul_cancel₀ (by rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact g₀.det.ne_zero),
        one_mul]
    rw [← ellToMat_det x₀, show ellToMat p₀ q₀ x₀ = δ'.1 from congrArg Units.val hg₀.symm, hdet']
    exact hdet_eq
  have ha₀_le : Valued.v a₀ ≤ WithZero.exp (-(m : ℤ)) := by
    have hsq : Valued.v a₀ ^ 2 ≤ WithZero.exp (-((2 * m : ℕ) : ℤ)) := by
      rw [← hδ'_nm, hnorm_pq]
      exact le_max_left _ _
    rcases eq_or_ne (Valued.v a₀) 0 with h0 | hne0
    · rw [h0]; exact zero_le
    · obtain ⟨ea, hea⟩ := WithZero.ne_zero_iff_exists.mp hne0
      rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
        ← WithZero.exp_nsmul, nsmul_eq_mul, WithZero.exp_le_exp] at hsq
      rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
        WithZero.exp_le_exp]
      omega
  rcases he_ram with rfl | rfl
  · simp only [↓reduceIte] at hη_nm hη_tr hO_eq
    have hTO := ell_e1_TO_eval hd h2 hσ hwσ hinert m s₀ γ δ g₀ p₀ q₀ a₀ b₀ hreg hnorm
      hirred_pq hx₀ hg₀ hη_nm hη_tr (hirred_res rfl) ha₀_le hb₀_v hδ'_nm
    exact ⟨hTO.1, hO_summ, hTO.2.trans hO_eq.symm⟩
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hη_nm hη_tr hO_eq
    have hTO := ell_e2_TO_eval hd h2 hσ hwσ hinert m s₀ γ δ g₀ p₀ q₀ a₀ b₀ hreg hnorm
      hirred_pq hx₀ hg₀ hη_nm hη_tr ha₀_le hb₀_v hδ'_nm
    exact ⟨hTO.1, hO_summ, hTO.2.trans hO_eq.symm⟩

lemma core_all {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (m : ℕ) (γ : GL (Fin 2) (New.LocField w))
    (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ) :
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let K_v := New.localIntGL (Fin 2) (w.below F)
    let Z_γ := twistedCent σ_loc γ
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField (w.below F))) := Subgroup.centralizer {δ}
    Summable (fun q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _) ↦
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      I_fn w m (q.out⁻¹ * γ * σ_loc q.out)) ∧
    Summable (fun q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _) ↦
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      J_fn (w.below F) m (q.out⁻¹ * δ * q.out)) ∧
    (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      I_fn w m (q.out⁻¹ * γ * σ_loc q.out)) =
    (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      J_fn (w.below F) m (q.out⁻¹ * δ * q.out)) := by
  by_cases hsplit : ∃ α : New.LocField (w.below F),
      α ^ 2 - (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace * α +
        (δ.det : New.LocField (w.below F)) = 0
  · exact core_split hd h2 hσ hwσ hinert m γ δ hreg hnorm hsplit
  · exact core_elliptic hd h2 hσ hwσ hinert m γ δ hreg hnorm hsplit

end CoreIdentityEllipticW

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- **Exact Haar-weighted Shintani Fundamental Lemma at inert places** for all `n`-fold convolution
powers `(T_w)^{⋆ n} ↔ (T_v ⋆ T_v - 2 q_v S_v)^{⋆ n}`. -/
theorem local_twisted_orbital_inert (d : ℕ) (hd : d.Prime) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (n : ℕ) :
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let K_v := New.localIntGL (Fin 2) (w.below F)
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
    let TO (φ : GL (Fin 2) (New.LocField w) → ℂ) : ℂ :=
      ∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
        commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        φ (q.out⁻¹ * γ * σ_loc q.out)
    let O (φ : GL (Fin 2) (New.LocField (w.below F)) → ℂ) : ℂ :=
      ∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
        φ (q.out⁻¹ * δ * q.out)
    TO (localConvPow w K_w (localSphericalHeckeT w) n) =
      O (localConvPow (w.below F) K_v (localInertBaseFn (w.below F)) n) := by
  have _ := hd8
  exact inert_reduction_to_core F hd h2 hσ w hwσ hinert
    (fun m γ' δ' hreg' hnorm' ↦ core_all hd h2 hσ hwσ hinert m γ' δ' hreg' hnorm')
    γ δ hreg hnorm n

end Lib.HilbertGalois.QBCI
