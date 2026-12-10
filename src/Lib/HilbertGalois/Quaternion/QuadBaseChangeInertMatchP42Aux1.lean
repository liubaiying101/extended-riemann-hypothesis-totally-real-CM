module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP11
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP22
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP39
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP41
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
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

lemma p42_ell_inv_eq {E : Type} [Field E] {p₀ q₀ : E}
    (hirred : ¬ ∃ α : E, α ^ 2 - p₀ * α + q₀ = 0)
    {x y_inv : EllAlg p₀ q₀} (hx : x ≠ 0) (hy_eq : y_inv * x = 1) :
    y_inv = ellCoe p₀ q₀ (ellNm x)⁻¹ * ellConj x := by
  have hmul := congrArg (fun z ↦ z * (ellCoe p₀ q₀ (ellNm x)⁻¹ * ellConj x)) hy_eq
  have hr : x * (ellCoe p₀ q₀ (ellNm x)⁻¹ * ellConj x) = 1 := by
    refine EllAlg.ext ?_ ?_
    · simp only [ell_mul_re, ell_mul_im, ellCoe_re, ellCoe_im, ellConj, ell_one_re, mul_zero,
        sub_zero, zero_mul, add_zero]
      have hne := ellNm_ne_zero hirred hx
      calc x.re * ((ellNm x)⁻¹ * (x.re + p₀ * x.im)) - q₀ * x.im * ((ellNm x)⁻¹ * (-x.im))
          = (ellNm x)⁻¹ * ellNm x := by simp only [ellNm]; ring
        _ = 1 := inv_mul_cancel₀ hne
    · simp only [ell_mul_re, ell_mul_im, ellCoe_re, ellCoe_im, ellConj, ell_one_im, mul_zero,
        zero_mul, sub_zero, add_zero]
      ring
  rw [mul_assoc, hr, mul_one, one_mul] at hmul
  exact hmul

lemma p42_Ud_normal {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    {p₀ q₀ : New.LocField (w.below F)}
    (hirred_w : ¬ ∃ α : New.LocField w,
      α ^ 2 - New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl p₀ * α +
        New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl q₀ = 0)
    (s : ℕ) :
    let v := w.below F
    let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    let K_w := New.localIntGL (Fin 2) w
    let Z_w := ellCentSubgroup hirred_w
    let U_w := Z_w ⊓ K_w
    let ϖ_w : (New.LocField w)ˣ := Units.map ι.toMonoidHom (New.uniformizer v)
    let h_d := diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ s)
    ((Z_w ⊓ K_w.map (MulAut.conj h_d).toMonoidHom).subgroupOf U_w).Normal := by
  constructor; intro n hn g
  obtain ⟨xn, hxn, hgn⟩ := n.2.1; obtain ⟨xg, hxg, hgg⟩ := g.2.1
  have hcomm : g.1 * n.1 = n.1 * g.1 := by
    apply Units.ext; change g.1.1 * n.1.1 = n.1.1 * g.1.1
    rw [congrArg Units.val hgg, congrArg Units.val hgn]
    exact (ellToMat_mul xg xn).symm.trans (by rw [mul_comm]; exact ellToMat_mul xn xg)
  have heq : g * n * g⁻¹ = n := Subtype.ext (by
    change g.1 * n.1 * g.1⁻¹ = n.1; rw [hcomm]; group)
  rwa [heq]

def p42_toEll {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (p₀ q₀ : New.LocField (w.below F))
    (g : GL (Fin 2) (New.LocField w)) :
    EllAlg (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl p₀)
      (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl q₀) :=
  ⟨g.1 0 0, g.1 1 0⟩

lemma p42_Zw_sigma {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {p₀ q₀ : New.LocField (w.below F)}
    (hirred_w : ¬ ∃ α : New.LocField w,
      α ^ 2 - New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl p₀ * α +
        New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl q₀ = 0)
    (g : GL (Fin 2) (New.LocField w)) (hg : g ∈ ellCentSubgroup hirred_w) :
    Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) g ∈
      ellCentSubgroup hirred_w := by
  obtain ⟨x, hx, rfl⟩ := hg
  change Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    (ellToMatGL hirred_w x hx) ∈ ellCentSubgroup hirred_w
  rw [ellSigma_toMatGL hσ hwσ hirred_w x hx]
  exact ⟨_, _, rfl⟩

def p42_y_ell {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {p₀ q₀ : New.LocField (w.below F)}
    (hirred_w : ¬ ∃ α : New.LocField w,
      α ^ 2 - New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl p₀ * α +
        New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl q₀ = 0)
    (y_γ : EllAlg (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl p₀)
      (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl q₀))
    (hy_γ : y_γ ≠ 0)
    (u : ↥(ellCentSubgroup hirred_w ⊓ New.localIntGL (Fin 2) w)) :
    EllAlg (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl p₀)
      (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl q₀) :=
  p42_toEll p₀ q₀ (u.1⁻¹ * ellToMatGL hirred_w y_γ hy_γ *
    Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) u.1)

lemma p42_y_ell_props {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (m : ℕ) (p₀ q₀ a₀ b₀ : New.LocField (w.below F))
    (hirred_w : ¬ ∃ α : New.LocField w,
      α ^ 2 - New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl p₀ * α +
        New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl q₀ = 0)
    (hnorm_w : ∀ x : EllAlg (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl p₀)
        (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl q₀),
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2) (WithZero.exp (-1) * Valued.v x.im ^ 2))
    (y_γ : EllAlg (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl p₀)
      (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl q₀))
    (hy_γ : y_γ ≠ 0)
    (hy_norm : y_γ * ellSigma hwσ y_γ =
      ⟨New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl a₀,
        New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl b₀⟩)
    (hy_nm : Valued.v (ellNm y_γ) = WithZero.exp (-(m : ℤ)))
    (u : ↥(ellCentSubgroup hirred_w ⊓ New.localIntGL (Fin 2) w)) :
    let y := p42_y_ell hwσ hirred_w y_γ hy_γ u
    (∃ hx : y ≠ 0, u.1⁻¹ * ellToMatGL hirred_w y_γ hy_γ *
      Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) u.1 =
        ellToMatGL hirred_w y hx) ∧
    y * ellSigma hwσ y =
      ⟨New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl a₀,
        New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl b₀⟩ ∧
    Valued.v (ellNm y) = WithZero.exp (-(m : ℤ)) ∧
    Valued.v y.re ≤ WithZero.exp (-((m / 2 : ℕ) : ℤ)) ∧
    Valued.v y.im ≤ WithZero.exp (-((m / 2 : ℕ) : ℤ)) := by
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map σ
  let Z_w := ellCentSubgroup hirred_w
  let γ' := ellToMatGL hirred_w y_γ hy_γ
  let y := p42_y_ell hwσ hirred_w y_γ hy_γ u
  have hZw_comm : ∀ a ∈ Z_w, ∀ b ∈ Z_w, a * b = b * a := by
    rintro a ⟨xa, hxa, rfl⟩ b ⟨xb, hxb, rfl⟩
    rw [← ellToMatGL_mul hirred_w hxa hxb, ← ellToMatGL_mul hirred_w hxb hxa]
    congr 1; exact mul_comm xa xb
  have htoEll_mul : ∀ g₁ ∈ Z_w, ∀ g₂ ∈ Z_w,
      p42_toEll p₀ q₀ (g₁ * g₂) = p42_toEll p₀ q₀ g₁ * p42_toEll p₀ q₀ g₂ := by
    rintro g₁ ⟨x₁, hx₁, rfl⟩ g₂ ⟨x₂, hx₂, rfl⟩
    rw [← ellToMatGL_mul hirred_w hx₁ hx₂]; rfl
  have htoEll_σ : ∀ g ∈ Z_w, p42_toEll p₀ q₀ (σ_loc g) = ellSigma hwσ (p42_toEll p₀ q₀ g) := by
    rintro g ⟨x, hx, rfl⟩
    change p42_toEll p₀ q₀ (Matrix.GeneralLinearGroup.map σ (ellToMatGL hirred_w x hx)) = _
    rw [ellSigma_toMatGL hσ hwσ hirred_w x hx]; rfl
  have hy_mat : ∃ hx : y ≠ 0, u.1⁻¹ * γ' * σ_loc u.1 = ellToMatGL hirred_w y hx := by
    have hmem : u.1⁻¹ * γ' * σ_loc u.1 ∈ Z_w :=
      Z_w.mul_mem (Z_w.mul_mem (Z_w.inv_mem u.2.1) ⟨y_γ, hy_γ, rfl⟩) (p42_Zw_sigma hσ hwσ hirred_w u.1 u.2.1)
    obtain ⟨x, hx, hxq⟩ := hmem
    have hxeq : x = y := by dsimp only [y, p42_y_ell, p42_toEll]; rw [hxq]; rfl
    subst hxeq; exact ⟨hx, hxq⟩
  have hy_norm_u : y * ellSigma hwσ y = ⟨New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl a₀,
      New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl b₀⟩ := by
    have h1 : u.1⁻¹ * γ' * σ_loc u.1 * σ_loc (u.1⁻¹ * γ' * σ_loc u.1) = γ' * σ_loc γ' := by
      have hinv : σ_loc (σ_loc u.1) = u.1 := by
        apply Units.ext; exact Matrix.ext fun i j ↦ locSigma_involutive F hσ hwσ (u.1.1 i j)
      have huσ : σ_loc (u.1⁻¹) = (σ_loc u.1)⁻¹ := map_inv σ_loc u.1
      rw [map_mul, map_mul, hinv, huσ]
      have hc1 : u.1⁻¹ * γ' = γ' * u.1⁻¹ := hZw_comm _ (Z_w.inv_mem u.2.1) _ ⟨y_γ, hy_γ, rfl⟩
      have hc2 : σ_loc u.1 * (σ_loc u.1)⁻¹ = 1 := mul_inv_cancel _
      calc u.1⁻¹ * γ' * σ_loc u.1 * ((σ_loc u.1)⁻¹ * σ_loc γ' * u.1)
          = (u.1⁻¹ * γ') * (σ_loc u.1 * (σ_loc u.1)⁻¹) * σ_loc γ' * u.1 := by group
        _ = (γ' * u.1⁻¹) * 1 * σ_loc γ' * u.1 := by rw [hc1, hc2]
        _ = γ' * (u.1⁻¹ * σ_loc γ') * u.1 := by group
        _ = γ' * (σ_loc γ' * u.1⁻¹) * u.1 := by
            rw [hZw_comm _ (Z_w.inv_mem u.2.1) _ (p42_Zw_sigma hσ hwσ hirred_w _ ⟨y_γ, hy_γ, rfl⟩)]
        _ = γ' * σ_loc γ' := by group
    have h2 : p42_toEll p₀ q₀ (γ' * σ_loc γ') = y_γ * ellSigma hwσ y_γ := by
      rw [htoEll_mul _ ⟨y_γ, hy_γ, rfl⟩ _ (p42_Zw_sigma hσ hwσ hirred_w _ ⟨y_γ, hy_γ, rfl⟩),
        htoEll_σ _ ⟨y_γ, hy_γ, rfl⟩]; rfl
    have h3 : p42_toEll p₀ q₀ (u.1⁻¹ * γ' * σ_loc u.1 * σ_loc (u.1⁻¹ * γ' * σ_loc u.1)) =
        y * ellSigma hwσ y := by
      have hm : u.1⁻¹ * γ' * σ_loc u.1 ∈ Z_w :=
        Z_w.mul_mem (Z_w.mul_mem (Z_w.inv_mem u.2.1) ⟨y_γ, hy_γ, rfl⟩) (p42_Zw_sigma hσ hwσ hirred_w u.1 u.2.1)
      rw [htoEll_mul _ hm _ (p42_Zw_sigma hσ hwσ hirred_w _ hm), htoEll_σ _ hm]; rfl
    rw [← h3, h1, h2, hy_norm]
  have hy_nm_u : Valued.v (ellNm y) = WithZero.exp (-(m : ℤ)) := by
    have hsq : Valued.v (ellNm y) ^ 2 = WithZero.exp (-((2 * m : ℕ) : ℤ)) := by
      calc Valued.v (ellNm y) ^ 2
          = Valued.v (ellNm y) * Valued.v (ellNm (ellSigma hwσ y)) := by
              rw [ellSigma_nm, v_locSigma F hwσ, sq]
        _ = Valued.v (ellNm (y * ellSigma hwσ y)) := by rw [ellNm_mul, map_mul]
        _ = Valued.v (ellNm (y_γ * ellSigma hwσ y_γ)) := by rw [hy_norm_u, hy_norm]
        _ = Valued.v (ellNm y_γ) ^ 2 := by
              rw [ellNm_mul, map_mul, ellSigma_nm, v_locSigma F hwσ, sq]
        _ = WithZero.exp (-((2 * m : ℕ) : ℤ)) := by
              rw [hy_nm, ← WithZero.exp_nsmul, nsmul_eq_mul]; congr 1; omega
    have hne0 : Valued.v (ellNm y) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hsq; exact WithZero.exp_ne_zero hsq.symm
    obtain ⟨ey, hey⟩ := WithZero.ne_zero_iff_exists.mp hne0
    rw [← hey, show (ey : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ey) from rfl,
      ← WithZero.exp_nsmul, nsmul_eq_mul, WithZero.exp_inj] at hsq
    rw [← hey, show (ey : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ey) from rfl,
      WithZero.exp_inj]
    omega
  have hy_re : Valued.v y.re ≤ WithZero.exp (-((m / 2 : ℕ) : ℤ)) := by
    have hsq : Valued.v y.re ^ 2 ≤ WithZero.exp (-(m : ℤ)) := by
      rw [← hy_nm_u, hnorm_w]; exact le_max_left _ _
    rcases eq_or_ne (Valued.v y.re) 0 with h0 | hne0
    · rw [h0]; exact zero_le
    · obtain ⟨ea, hea⟩ := WithZero.ne_zero_iff_exists.mp hne0
      rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
        ← WithZero.exp_nsmul, nsmul_eq_mul, WithZero.exp_le_exp] at hsq
      rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
        WithZero.exp_le_exp]
      omega
  have hy_im : Valued.v y.im ≤ WithZero.exp (-((m / 2 : ℕ) : ℤ)) := by
    have hsq : WithZero.exp (-1) * Valued.v y.im ^ 2 ≤ WithZero.exp (-(m : ℤ)) := by
      rw [← hy_nm_u, hnorm_w]; exact le_max_right _ _
    rcases eq_or_ne (Valued.v y.im) 0 with h0 | hne0
    · rw [h0]; exact zero_le
    · obtain ⟨eb, heb⟩ := WithZero.ne_zero_iff_exists.mp hne0
      rw [← heb, show (eb : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd eb) from rfl,
        ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add, WithZero.exp_le_exp] at hsq
      rw [← heb, show (eb : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd eb) from rfl,
        WithZero.exp_le_exp]
      omega
  exact ⟨hy_mat, hy_norm_u, hy_nm_u, hy_re, hy_im⟩

lemma p42_y_mul {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {p₀ q₀ : New.LocField (w.below F)}
    (hirred_w : ¬ ∃ α : New.LocField w,
      α ^ 2 - New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl p₀ * α +
        New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl q₀ = 0)
    (y_γ : EllAlg (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl p₀)
      (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl q₀))
    (hy_γ : y_γ ≠ 0)
    (u₁ u₂ : ↥(ellCentSubgroup hirred_w ⊓ New.localIntGL (Fin 2) w)) :
    p42_y_ell hwσ hirred_w y_γ hy_γ (u₁ * u₂) =
      p42_y_ell hwσ hirred_w y_γ hy_γ u₁ *
        p42_toEll p₀ q₀ (u₂.1⁻¹ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) u₂.1) := by
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map σ
  let Z_w := ellCentSubgroup hirred_w
  let γ' := ellToMatGL hirred_w y_γ hy_γ
  dsimp only [p42_y_ell]
  have hZw_comm : ∀ a ∈ Z_w, ∀ b ∈ Z_w, a * b = b * a := by
    rintro a ⟨xa, hxa, rfl⟩ b ⟨xb, hxb, rfl⟩
    rw [← ellToMatGL_mul hirred_w hxa hxb, ← ellToMatGL_mul hirred_w hxb hxa]
    congr 1; exact mul_comm xa xb
  have h1 : (u₁ * u₂).1⁻¹ * γ' * σ_loc (u₁ * u₂).1 =
      (u₁.1⁻¹ * γ' * σ_loc u₁.1) * (u₂.1⁻¹ * σ_loc u₂.1) := by
    change (u₁.1 * u₂.1)⁻¹ * γ' * σ_loc (u₁.1 * u₂.1) = _
    rw [map_mul, mul_inv_rev]
    have hcomm := hZw_comm (u₂.1⁻¹) (Z_w.inv_mem u₂.2.1) (u₁.1⁻¹ * γ' * σ_loc u₁.1)
      (Z_w.mul_mem (Z_w.mul_mem (Z_w.inv_mem u₁.2.1) ⟨y_γ, hy_γ, rfl⟩) (p42_Zw_sigma hσ hwσ hirred_w u₁.1 u₁.2.1))
    calc u₂.1⁻¹ * u₁.1⁻¹ * γ' * (σ_loc u₁.1 * σ_loc u₂.1)
        = u₂.1⁻¹ * (u₁.1⁻¹ * γ' * σ_loc u₁.1) * σ_loc u₂.1 := by group
      _ = (u₁.1⁻¹ * γ' * σ_loc u₁.1) * u₂.1⁻¹ * σ_loc u₂.1 := by rw [hcomm]
      _ = (u₁.1⁻¹ * γ' * σ_loc u₁.1) * (u₂.1⁻¹ * σ_loc u₂.1) := by group
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := Z_w.mul_mem (Z_w.mul_mem (Z_w.inv_mem u₁.2.1) ⟨y_γ, hy_γ, rfl⟩)
    (p42_Zw_sigma hσ hwσ hirred_w u₁.1 u₁.2.1)
  obtain ⟨x₂, hx₂, hx₂_eq⟩ := Z_w.mul_mem (Z_w.inv_mem u₂.2.1) (p42_Zw_sigma hσ hwσ hirred_w u₂.1 u₂.2.1)
  rw [h1, hx₁_eq, hx₂_eq, ← ellToMatGL_mul hirred_w hx₁ hx₂]; rfl

lemma p42_I_iff {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (m : ℕ) (p₀ q₀ a₀ b₀ : New.LocField (w.below F))
    (hq₀ : Valued.v q₀ = WithZero.exp (-1))
    (hp₀ : Valued.v p₀ ≤ WithZero.exp (-1))
    (hirred_w : ¬ ∃ α : New.LocField w,
      α ^ 2 - New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl p₀ * α +
        New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl q₀ = 0)
    (hnorm_w : ∀ x : EllAlg (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl p₀)
        (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl q₀),
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2) (WithZero.exp (-1) * Valued.v x.im ^ 2))
    (y_γ : EllAlg (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl p₀)
      (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl q₀))
    (hy_γ : y_γ ≠ 0)
    (hy_norm : y_γ * ellSigma hwσ y_γ =
      ⟨New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl a₀,
        New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl b₀⟩)
    (hy_nm : Valued.v (ellNm y_γ) = WithZero.exp (-(m : ℤ)))
    (t : ℕ) (u : ↥(ellCentSubgroup hirred_w ⊓ New.localIntGL (Fin 2) w)) :
    let v := w.below F
    let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
    let σ_loc := Matrix.GeneralLinearGroup.map σ
    let ϖ_w : (New.LocField w)ˣ := Units.map ι.toMonoidHom (New.uniformizer v)
    let h_d := diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ t)
    I_fn w m ((u.1 * h_d)⁻¹ * ellToMatGL hirred_w y_γ hy_γ * σ_loc (u.1 * h_d)) = 1 ↔
      Valued.v (p42_y_ell hwσ hirred_w y_γ hy_γ u).im ≤ WithZero.exp (-(t : ℤ)) := by
  intro v ι σ σ_loc ϖ_w h_d
  have hιq₀ : Valued.v (ι q₀) = WithZero.exp (-1) := by rwa [v_locIncl_inert F hd h2 hσ hwσ hinert]
  have hιp₀ : Valued.v (ι p₀) ≤ WithZero.exp (-1) := by rwa [v_locIncl_inert F hd h2 hσ hwσ hinert]
  have hσ_ϖw : σ ϖ_w.1 = ϖ_w.1 := locSigma_comp_locIncl F hwσ _
  have hϖw_v : Valued.v ϖ_w.1 = WithZero.exp (-1) := by
    change Valued.v (ι (New.uniformizer v).1) = _
    rw [v_locIncl_inert F hd h2 hσ hwσ hinert, New.v_uniformizer]
  obtain ⟨⟨hx_y, hy_eq⟩, _, hy_nm_u, hy_re, hy_im⟩ :=
    p42_y_ell_props hσ hwσ m p₀ q₀ a₀ b₀ hirred_w hnorm_w y_γ hy_γ hy_norm hy_nm u
  let y := p42_y_ell hwσ hirred_w y_γ hy_γ u
  have hσ_hd : σ_loc h_d = h_d := by
    dsimp only [h_d, σ_loc]
    rw [map_diagGL2, map_one, map_pow]
    congr 1; exact Units.ext (by simp [Units.coe_map, hσ_ϖw])
  have hconj : (u.1 * h_d)⁻¹ * ellToMatGL hirred_w y_γ hy_γ * σ_loc (u.1 * h_d) =
      h_d⁻¹ * (u.1⁻¹ * ellToMatGL hirred_w y_γ hy_γ * σ_loc u.1) * h_d := by
    rw [map_mul, hσ_hd]; group
  have hinv_d : (h_d⁻¹).1 = Matrix.diagonal ![1, ϖ_w.1 ^ (-((t : ℤ)))] := by
    have hu : (ϖ_w ^ t)⁻¹ = ϖ_w ^ (-((t : ℤ))) := by rw [← zpow_natCast, ← zpow_neg]
    change ((diagGL2 (1 : (New.LocField w)ˣ) (ϖ_w ^ t))⁻¹).1 = _
    rw [diagGL2_inv, inv_one, hu]
    refine Matrix.ext fun a b ↦ ?_; fin_cases a <;> fin_cases b <;> simp [diagGL2_val]
  have hd_val : h_d.1 = Matrix.diagonal ![1, (ϖ_w.1 : New.LocField w) ^ t] := by
    refine Matrix.ext fun a b ↦ ?_; fin_cases a <;> fin_cases b <;> simp [h_d, diagGL2_val]
  have hmat : (h_d⁻¹ * (u.1⁻¹ * ellToMatGL hirred_w y_γ hy_γ * σ_loc u.1) * h_d).1 =
      !![y.re, -ι q₀ * y.im * (ϖ_w.1 : New.LocField w) ^ t;
        ϖ_w.1 ^ (-((t : ℤ))) * y.im, y.re + ι p₀ * y.im] := by
    rw [Units.val_mul, Units.val_mul, hinv_d, hd_val, hy_eq]
    refine Matrix.ext fun a b ↦ ?_
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · simp [ellToMatGL, ellToMat, Matrix.mul_apply, Fin.sum_univ_two, y, ι]
    · obtain rfl := Fin.eq_zero b'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
      simp [ellToMatGL, ellToMat, Matrix.mul_apply, Fin.sum_univ_two, y, ι]
    · obtain rfl := Fin.eq_zero a'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
      simp [ellToMatGL, ellToMat, Matrix.mul_apply, Fin.sum_univ_two, y, ι]
    · obtain rfl := Fin.eq_zero a'; obtain rfl := Fin.eq_zero b'
      rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
      simp [ellToMatGL, ellToMat, Matrix.mul_apply, Fin.sum_univ_two, y, ι]
      rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero t ϖ_w.ne_zero), one_mul]
  have hdet_ok : Valued.v ((u.1 * h_d)⁻¹ * ellToMatGL hirred_w y_γ hy_γ * σ_loc (u.1 * h_d)).1.det =
      WithZero.exp (-(m : ℤ)) := by
    rw [hconj, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul,
      det_val_inv_GL, map_inv₀, mul_right_comm,
      inv_mul_cancel₀ (Valued.v.ne_zero_iff.mpr (by rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact h_d.det.ne_zero)),
      one_mul, hy_eq, show (ellToMatGL hirred_w y hx_y).1.det = ellNm y from ellToMat_det y, hy_nm_u]
  rw [hconj, I_fn]
  rw [show Valued.v (h_d⁻¹ * (u.1⁻¹ * ellToMatGL hirred_w y_γ hy_γ * σ_loc u.1) * h_d).1.det = WithZero.exp (-(m : ℤ)) from by
    rwa [← hconj]]
  simp only [and_true, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  have h00_ok : Valued.v y.re ≤ 1 := hy_re.trans (WithZero.exp_le_exp.mpr (by omega))
  have him1 : Valued.v y.im ≤ 1 := hy_im.trans (WithZero.exp_le_exp.mpr (by omega))
  have h01_ok : Valued.v (-ι q₀ * y.im * (ϖ_w.1 : New.LocField w) ^ t) ≤ 1 := by
    rw [show -ι q₀ * y.im * (ϖ_w.1 : New.LocField w) ^ t = -(ι q₀ * y.im * ϖ_w.1 ^ t) by ring,
      Valuation.map_neg Valued.v, map_mul, map_mul, hιq₀, map_pow, hϖw_v,
      ← WithZero.exp_nsmul, nsmul_eq_mul]
    exact mul_le_one' (mul_le_one' (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega) him1)
      (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
  have h11_ok : Valued.v (y.re + ι p₀ * y.im) ≤ 1 :=
    Valued.v.map_add_le h00_ok (by
      rw [map_mul]
      exact mul_le_one' (hιp₀.trans (WithZero.exp_le_exp.mpr (by omega))) him1)
  have h10_iff : Valued.v (ϖ_w.1 ^ (-((t : ℤ))) * y.im) ≤ 1 ↔
      Valued.v y.im ≤ WithZero.exp (-(t : ℤ)) := by
    rw [map_mul, map_zpow₀, hϖw_v, ← WithZero.exp_zsmul, smul_eq_mul,
      show -((t : ℤ)) * -1 = (t : ℤ) by ring]
    constructor
    · intro h
      calc Valued.v y.im = WithZero.exp (-(t : ℤ)) * (WithZero.exp (t : ℤ) * Valued.v y.im) := by
            rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
        _ ≤ WithZero.exp (-(t : ℤ)) * 1 := mul_le_mul_of_nonneg_left h zero_le
        _ = WithZero.exp (-(t : ℤ)) := mul_one _
    · intro h
      calc WithZero.exp (t : ℤ) * Valued.v y.im
          ≤ WithZero.exp (t : ℤ) * WithZero.exp (-(t : ℤ)) :=
            mul_le_mul_of_nonneg_left h zero_le
        _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  rw [hmat]
  constructor
  · intro h; exact h10_iff.mp (h 1 0)
  · intro h a b
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · simpa using h00_ok
    · obtain rfl := Fin.eq_zero b'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; exact h01_ok
    · obtain rfl := Fin.eq_zero a'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; exact h10_iff.mpr h
    · obtain rfl := Fin.eq_zero a'; obtain rfl := Fin.eq_zero b'
      rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]; exact h11_ok

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
