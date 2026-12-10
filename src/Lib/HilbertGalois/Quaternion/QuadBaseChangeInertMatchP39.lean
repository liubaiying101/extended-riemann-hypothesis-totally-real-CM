module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP21
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP27
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP38
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityEllipticW

lemma ell_e2_irred_norm_w {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    {p₀ q₀ : New.LocField (w.below F)}
    (hq₀ : Valued.v q₀ = WithZero.exp (-1))
    (hp₀ : Valued.v p₀ ≤ WithZero.exp (-1)) :
    let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
    (¬ ∃ α : New.LocField w, α ^ 2 - ι p₀ * α + ι q₀ = 0) ∧
    (∀ x : EllAlg (ι p₀) (ι q₀),
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2) (WithZero.exp (-1) * Valued.v x.im ^ 2)) := by
  intro ι
  have hιq₀ : Valued.v (ι q₀) = WithZero.exp (-1) := by
    rwa [v_locIncl_inert F hd h2 hσ hwσ hinert]
  have hιp₀ : Valued.v (ι p₀) ≤ WithZero.exp (-1) := by
    rwa [v_locIncl_inert F hd h2 hσ hwσ hinert]
  have hirred_w : ¬ ∃ α : New.LocField w, α ^ 2 - ι p₀ * α + ι q₀ = 0 := by
    rintro ⟨α, hα⟩
    have hα_ne : α ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero, mul_zero, sub_self, zero_add] at hα
      rw [hα, map_zero] at hιq₀
      exact WithZero.exp_ne_zero hιq₀.symm
    obtain ⟨ea, hea⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hα_ne)
    let k : ℤ := Multiplicative.toAdd ea
    have hα_v : Valued.v α = WithZero.exp k := hea.symm
    have hsq_v : Valued.v (α ^ 2) = WithZero.exp (2 * k) := by
      rw [map_pow, hα_v, ← WithZero.exp_nsmul, nsmul_eq_mul]; norm_cast
    have hlin_v : Valued.v (ι p₀ * α) ≤ WithZero.exp (-1 + k) := by
      rw [map_mul, hα_v]
      calc Valued.v (ι p₀) * WithZero.exp k ≤ WithZero.exp (-1) * WithZero.exp k :=
            mul_le_mul_of_nonneg_right hιp₀ zero_le
        _ = WithZero.exp (-1 + k) := (WithZero.exp_add _ _).symm
    rcases le_or_gt 0 k with hk0 | hk_neg
    · have heq : α ^ 2 = ι p₀ * α - ι q₀ := by linear_combination hα
      have h_rhs : Valued.v (ι p₀ * α - ι q₀) < Valued.v (α ^ 2) := by
        calc Valued.v (ι p₀ * α - ι q₀)
            ≤ max (Valued.v (ι p₀ * α)) (Valued.v (ι q₀)) :=
              Valued.v.map_sub_le (le_max_left _ _) (le_max_right _ _)
          _ ≤ max (WithZero.exp (-1 + k)) (WithZero.exp (-1)) := max_le_max hlin_v hιq₀.le
          _ < WithZero.exp (2 * k) := max_lt
              (WithZero.exp_lt_exp.mpr (by omega))
              (WithZero.exp_lt_exp.mpr (by omega))
          _ = Valued.v (α ^ 2) := hsq_v.symm
      rw [heq] at h_rhs
      exact lt_irrefl _ h_rhs
    · have heq : -ι q₀ = α ^ 2 - ι p₀ * α := by linear_combination -hα
      have h_rhs : Valued.v (α ^ 2 - ι p₀ * α) < Valued.v (-ι q₀) := by
        calc Valued.v (α ^ 2 - ι p₀ * α)
            ≤ max (Valued.v (α ^ 2)) (Valued.v (ι p₀ * α)) :=
              Valued.v.map_sub_le (le_max_left _ _) (le_max_right _ _)
          _ ≤ max (WithZero.exp (2 * k)) (WithZero.exp (-1 + k)) := max_le_max hsq_v.le hlin_v
          _ < WithZero.exp (-1) := max_lt
              (WithZero.exp_lt_exp.mpr (by omega))
              (WithZero.exp_lt_exp.mpr (by omega))
          _ = Valued.v (-ι q₀) := by rw [Valuation.map_neg Valued.v, hιq₀]
      rw [heq] at h_rhs
      exact lt_irrefl _ h_rhs
  refine ⟨hirred_w, fun x ↦ ?_⟩
  rcases eq_or_ne x.re 0 with ha | ha <;> rcases eq_or_ne x.im 0 with hb | hb
  · have hx0 : x = 0 := EllAlg.ext ha hb
    rw [hx0, show ellNm (0 : EllAlg (ι p₀) (ι q₀)) = 0 from by simp [ellNm],
      ell_zero_re, ell_zero_im, map_zero, zero_pow two_ne_zero, mul_zero, max_self]
  · have hnm : ellNm x = ι q₀ * x.im ^ 2 := by simp [ellNm, ha]
    rw [hnm, map_mul, hιq₀, map_pow, ha, map_zero, zero_pow two_ne_zero,
      max_eq_right zero_le]
  · have hnm : ellNm x = x.re ^ 2 := by simp [ellNm, hb]
    rw [hnm, map_pow, hb, map_zero, zero_pow two_ne_zero, mul_zero, max_eq_left zero_le]
  · let x₁ : EllAlg (ι p₀) (ι q₀) := ⟨x.re, 0⟩
    let x₂ : EllAlg (ι p₀) (ι q₀) := ⟨0, x.im⟩
    have hx : x = x₁ + x₂ := by ext <;> simp [x₁, x₂]
    have hx₁ : Valued.v (ellNm x₁) = Valued.v x.re ^ 2 := by
      simp [ellNm, x₁]
    have hx₂ : Valued.v (ellNm x₂) = WithZero.exp (-1) * Valued.v x.im ^ 2 := by
      simp [ellNm, x₂, map_mul, hιq₀]
    have hne : Valued.v (ellNm x₁) ≠ Valued.v (ellNm x₂) := by
      rw [hx₁, hx₂]
      intro heq
      obtain ⟨ea, hea⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr ha)
      obtain ⟨eb, heb⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hb)
      rw [← hea, ← heb,
        show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
        show (eb : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd eb) from rfl,
        ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, nsmul_eq_mul, nsmul_eq_mul,
        ← WithZero.exp_add, WithZero.exp_inj] at heq
      omega
    conv_lhs => rw [hx]
    rw [v_ellNm_add_eq_of_ne w hirred_w hne, hx₁, hx₂]

def ellSigma {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {p₀ q₀ : New.LocField (w.below F)}
    (x : EllAlg (New.locMap (algebraMap F (quadExtField F d)) rfl p₀)
      (New.locMap (algebraMap F (quadExtField F d)) rfl q₀)) :
    EllAlg (New.locMap (algebraMap F (quadExtField F d)) rfl p₀)
      (New.locMap (algebraMap F (quadExtField F d)) rfl q₀) :=
  ⟨New.locMap (quadExtGalAut F d).toRingHom hwσ x.re,
    New.locMap (quadExtGalAut F d).toRingHom hwσ x.im⟩

lemma ellSigma_mul {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {p₀ q₀ : New.LocField (w.below F)}
    (x y : EllAlg (New.locMap (algebraMap F (quadExtField F d)) rfl p₀)
      (New.locMap (algebraMap F (quadExtField F d)) rfl q₀)) :
    ellSigma hwσ (x * y) = ellSigma hwσ x * ellSigma hwσ y := by
  ext <;> dsimp only [ellSigma] <;>
    simp only [ell_mul_re, ell_mul_im, map_sub, map_add, map_mul] <;>
    rw [locSigma_comp_locIncl F hwσ]

lemma ellSigma_sq {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {p₀ q₀ : New.LocField (w.below F)}
    (x : EllAlg (New.locMap (algebraMap F (quadExtField F d)) rfl p₀)
      (New.locMap (algebraMap F (quadExtField F d)) rfl q₀)) :
    ellSigma hwσ (ellSigma hwσ x) = x := by
  ext <;> dsimp only [ellSigma] <;> rw [locSigma_involutive F hσ hwσ]

lemma ellSigma_nm {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {p₀ q₀ : New.LocField (w.below F)}
    (x : EllAlg (New.locMap (algebraMap F (quadExtField F d)) rfl p₀)
      (New.locMap (algebraMap F (quadExtField F d)) rfl q₀)) :
    ellNm (ellSigma hwσ x) = New.locMap (quadExtGalAut F d).toRingHom hwσ (ellNm x) := by
  dsimp only [ellSigma, ellNm]
  simp only [map_add, map_mul, map_pow]
  rw [locSigma_comp_locIncl F hwσ, locSigma_comp_locIncl F hwσ]

lemma ellSigma_ne_zero {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {p₀ q₀ : New.LocField (w.below F)}
    {x : EllAlg (New.locMap (algebraMap F (quadExtField F d)) rfl p₀)
      (New.locMap (algebraMap F (quadExtField F d)) rfl q₀)} (hx : x ≠ 0) :
    ellSigma hwσ x ≠ 0 := fun h0 ↦ hx <| by
  have := congrArg (ellSigma hwσ) h0
  rw [ellSigma_sq hσ hwσ] at this
  exact this.trans (by ext <;> simp [ellSigma])

lemma ellSigma_toMatGL {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {p₀ q₀ : New.LocField (w.below F)}
    (hirred_w : ¬ ∃ α : New.LocField w,
      α ^ 2 - New.locMap (algebraMap F (quadExtField F d)) rfl p₀ * α +
        New.locMap (algebraMap F (quadExtField F d)) rfl q₀ = 0)
    (x : EllAlg (New.locMap (algebraMap F (quadExtField F d)) rfl p₀)
      (New.locMap (algebraMap F (quadExtField F d)) rfl q₀)) (hx : x ≠ 0) :
    Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
      (ellToMatGL hirred_w x hx) =
      ellToMatGL hirred_w (ellSigma hwσ x) (ellSigma_ne_zero hσ hwσ hx) := by
  apply Units.ext; refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · rfl
  · change New.locMap (quadExtGalAut F d).toRingHom hwσ
        (-New.locMap (algebraMap F (quadExtField F d)) rfl q₀ * x.im) = _
    simp only [map_neg, map_mul, locSigma_comp_locIncl F hwσ]; rfl
  · rfl
  · change New.locMap (quadExtGalAut F d).toRingHom hwσ
        (x.re + New.locMap (algebraMap F (quadExtField F d)) rfl p₀ * x.im) = _
    simp only [map_add, map_mul, locSigma_comp_locIncl F hwσ]; rfl

lemma doubleCoset_sigma_rep_fin_and_tsum {G I : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G]
    (Z K U₀ Λ : Subgroup G)
    (hZ_comm : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a)
    (hZ_closed : IsClosed (Z : Set G))
    (hU_le : U₀ ≤ Z) (hU_cpt : IsCompact (U₀ : Set G))
    (hU_max : ∀ V : Subgroup G, V ≤ Z → IsCompact (V : Set G) → V ≤ U₀)
    (hΛ_le : Λ ≤ Z) (hΛU : ∀ z ∈ Z, ∃ l ∈ Λ, ∃ u ∈ U₀, z = l * u)
    (hΛU_disj : ∀ x, x ∈ Λ → x ∈ U₀ → x = 1)
    (hK_open : IsOpen (K : Set G)) (hK_cpt : IsCompact (K : Set G))
    (rep : I → G) (hbij : Function.Bijective (fun i : I ↦ DoubleCoset.mk Z K (rep i)))
    (f : G → ℂ)
    (hf_inv : ∀ a b : G, DoubleCoset.mk Λ K a = DoubleCoset.mk Λ K b → f a = f b)
    (h_vanish : {i : I | ∃ u : U₀ ⧸ (Z ⊓ K.map (MulAut.conj (rep i)).toMonoidHom).subgroupOf U₀,
      f (u.out.1 * rep i) ≠ 0}.Finite) :
    {x : DoubleCoset.Quotient (Λ : Set G) (K : Set G) | f x.out ≠ 0}.Finite ∧
    (∑' x : DoubleCoset.Quotient (Λ : Set G) (K : Set G), f x.out =
      ∑' i : I, ∑' u : U₀ ⧸ (Z ⊓ K.map (MulAut.conj (rep i)).toMonoidHom).subgroupOf U₀,
        f (u.out.1 * rep i)) := by
  classical
  let H : G → Subgroup G := fun g ↦ Z ⊓ K.map (MulAut.conj g).toMonoidHom
  have hH_le (g : G) : H g ≤ U₀ := by
    refine hU_max (H g) inf_le_left ?_
    have hKg_cpt : IsCompact ((K.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) := by
      have himg : ((K.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) =
          (fun k : G ↦ g * k * g⁻¹) '' (K : Set G) := by ext y; simp [MulAut.conj_apply]
      rw [himg]
      exact hK_cpt.image ((continuous_const.mul continuous_id).mul continuous_const)
    exact hKg_cpt.of_isClosed_subset (hZ_closed.inter hKg_cpt.isClosed) Set.inter_subset_right
  have hH_fin (g : G) : Finite (U₀ ⧸ (H g).subgroupOf U₀) := by
    have hKg_open : IsOpen ((K.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) := by
      have himg : ((K.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) =
          (fun y : G ↦ g⁻¹ * y * g) ⁻¹' (K : Set G) := by
        ext y
        simp only [SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Set.mem_preimage]
        exact ⟨fun ⟨k, hk, heq⟩ ↦ by
            have hconj : g⁻¹ * ((MulAut.conj g) k) * g = k := by rw [MulAut.conj_apply]; group
            rw [← heq, hconj]; exact hk,
          fun hk ↦ ⟨g⁻¹ * y * g, hk, by rw [MulAut.conj_apply]; group⟩⟩
      rw [himg]
      exact hK_open.preimage ((continuous_const.mul continuous_id).mul continuous_const)
    let _ : DiscreteTopology (U₀ ⧸ (H g).subgroupOf U₀) := by
      refine QuotientGroup.discreteTopology ?_
      rw [show ((H g).subgroupOf U₀ : Set U₀) = ((↑) : U₀ → G) ⁻¹' (H g : Set G) from rfl]
      change IsOpen (((↑) : U₀ → G) ⁻¹' ((Z : Set G) ∩ (K.map (MulAut.conj g).toMonoidHom : Set G)))
      have hZ_univ : ((↑) : U₀ → G) ⁻¹' (Z : Set G) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun (u : U₀) ↦ hU_le u.2
      rw [Set.preimage_inter, hZ_univ, Set.univ_inter]
      exact hKg_open.preimage continuous_subtypeVal
    let _ : CompactSpace U₀ := isCompact_iff_compactSpace.mp hU_cpt
    exact finite_of_compact_of_discrete
  let eqv_I : I ≃ DoubleCoset.Quotient (Z : Set G) (K : Set G) := Equiv.ofBijective _ hbij
  let p : DoubleCoset.Quotient (Λ : Set G) (K : Set G) → DoubleCoset.Quotient (Z : Set G) (K : Set G) :=
    Quotient.map' id fun a b hab ↦
      let ⟨x, hx, y, hy, hxy⟩ := DoubleCoset.rel_iff.mp hab
      DoubleCoset.rel_iff.mpr ⟨x, hΛ_le hx, y, hy, hxy⟩
  have hp_mk (g : G) : p (DoubleCoset.mk Λ K g) = DoubleCoset.mk Z K g := rfl
  let fibEquiv (i : I) :
      (U₀ ⧸ (H (rep i)).subgroupOf U₀) ≃
        {x : DoubleCoset.Quotient (Λ : Set G) (K : Set G) // p x = eqv_I i} :=
    Equiv.ofBijective
      (fun r ↦ Quotient.liftOn' r
        (fun u ↦ ⟨DoubleCoset.mk Λ K (u.1 * rep i), by
          rw [hp_mk]; change DoubleCoset.mk Z K (u.1 * rep i) = DoubleCoset.mk Z K (rep i)
          exact DoubleCoset.eq.mpr ⟨u.1⁻¹, hU_le (U₀.inv_mem u.2), 1, K.one_mem, by group⟩⟩)
        fun u₁ u₂ hu ↦ Subtype.ext <| DoubleCoset.eq.mpr <| by
          have hk : (u₁⁻¹ * u₂).1 ∈ K.map (MulAut.conj (rep i)).toMonoidHom :=
            (QuotientGroup.leftRel_apply.mp hu).2
          simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hk
          obtain ⟨k, hkK, hk_eq⟩ := hk
          refine ⟨1, Λ.one_mem, k, hkK, ?_⟩
          have hk_eq' : rep i * k * (rep i)⁻¹ = u₁.1⁻¹ * u₂.1 := hk_eq
          calc u₂.1 * rep i = u₁.1 * (u₁.1⁻¹ * u₂.1) * rep i := by group
            _ = u₁.1 * (rep i * k * (rep i)⁻¹) * rep i := by rw [hk_eq']
            _ = 1 * (u₁.1 * rep i) * k := by group)
      ⟨fun r₁ r₂ hr ↦ by
        induction r₁ using QuotientGroup.induction_on with | _ u₁ =>
        induction r₂ using QuotientGroup.induction_on with | _ u₂ =>
        have hmk : DoubleCoset.mk Λ K (u₁.1 * rep i) = DoubleCoset.mk Λ K (u₂.1 * rep i) :=
          congrArg Subtype.val hr
        obtain ⟨l, hl, k, hk, heq⟩ := DoubleCoset.eq.mp hmk
        have hmem_K : u₂.1 * u₁.1⁻¹ * l⁻¹ ∈ K.map (MulAut.conj (rep i)).toMonoidHom := by
          refine ⟨k, hk, ?_⟩
          simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          have h1 : l⁻¹ * u₂.1 = u₂.1 * l⁻¹ := hZ_comm l⁻¹ (hΛ_le (Λ.inv_mem hl)) u₂.1 (hU_le u₂.2)
          have h2 : u₁.1⁻¹ * (u₂.1 * l⁻¹) = (u₂.1 * l⁻¹) * u₁.1⁻¹ :=
            hZ_comm u₁.1⁻¹ (hU_le (U₀.inv_mem u₁.2)) (u₂.1 * l⁻¹)
              (Z.mul_mem (hU_le u₂.2) (hΛ_le (Λ.inv_mem hl)))
          have h3 := hZ_comm l⁻¹ (hΛ_le (Λ.inv_mem hl)) u₁.1⁻¹ (hU_le (U₀.inv_mem u₁.2))
          calc rep i * k * (rep i)⁻¹
              = u₁.1⁻¹ * l⁻¹ * (l * (u₁.1 * rep i) * k) * (rep i)⁻¹ := by group
            _ = u₁.1⁻¹ * l⁻¹ * (u₂.1 * rep i) * (rep i)⁻¹ := by rw [← heq]
            _ = u₁.1⁻¹ * (l⁻¹ * u₂.1) := by group
            _ = u₁.1⁻¹ * (u₂.1 * l⁻¹) := by rw [h1]
            _ = u₂.1 * l⁻¹ * u₁.1⁻¹ := h2
            _ = u₂.1 * (u₁.1⁻¹ * l⁻¹) := by rw [mul_assoc, h3, ← mul_assoc]
            _ = u₂.1 * u₁.1⁻¹ * l⁻¹ := by group
        have hmem_Z : u₂.1 * u₁.1⁻¹ * l⁻¹ ∈ Z :=
          Z.mul_mem (Z.mul_mem (hU_le u₂.2) (hU_le (U₀.inv_mem u₁.2))) (hΛ_le (Λ.inv_mem hl))
        have hmem_U : u₂.1 * u₁.1⁻¹ * l⁻¹ ∈ U₀ := hH_le (rep i) ⟨hmem_Z, hmem_K⟩
        have hl_U : l ∈ U₀ := by
          have hl1 : l = (u₂.1 * u₁.1⁻¹ * l⁻¹)⁻¹ * (u₂.1 * u₁.1⁻¹) := by group
          rw [hl1]
          exact U₀.mul_mem (U₀.inv_mem hmem_U) (U₀.mul_mem u₂.2 (U₀.inv_mem u₁.2))
        obtain rfl : l = 1 := hΛU_disj l hl hl_U
        apply QuotientGroup.eq.mpr
        have hcomm := hZ_comm u₁.1⁻¹ (hU_le (U₀.inv_mem u₁.2)) u₂.1 (hU_le u₂.2)
        have hk' : u₁.1⁻¹ * u₂.1 ∈ K.map (MulAut.conj (rep i)).toMonoidHom := by
          rw [hcomm]; simpa using hmem_K
        exact ⟨Z.mul_mem (hU_le (U₀.inv_mem u₁.2)) (hU_le u₂.2), hk'⟩,
      fun ⟨x, hx⟩ ↦ by
        have hx' : DoubleCoset.mk Z K x.out = DoubleCoset.mk Z K (rep i) := by
          have hxout : DoubleCoset.mk Λ K x.out = x := Quotient.out_eq x
          calc DoubleCoset.mk Z K x.out = p (DoubleCoset.mk Λ K x.out) := (hp_mk x.out).symm
            _ = p x := congrArg p hxout
            _ = eqv_I i := hx
            _ = DoubleCoset.mk Z K (rep i) := rfl
        obtain ⟨z, hz, k, hk, heq⟩ := DoubleCoset.eq.mp hx'
        obtain ⟨l, hl, u, hu, rfl⟩ := hΛU z hz
        refine ⟨QuotientGroup.mk ⟨u⁻¹, U₀.inv_mem hu⟩, Subtype.ext ?_⟩
        change DoubleCoset.mk Λ K (u⁻¹ * rep i) = x
        rw [← (Quotient.out_eq x : DoubleCoset.mk Λ K x.out = x)]
        apply DoubleCoset.eq.mpr
        refine ⟨l⁻¹, Λ.inv_mem hl, k⁻¹, K.inv_mem hk, ?_⟩
        have hcomm : l⁻¹ * u⁻¹ = u⁻¹ * l⁻¹ :=
          hZ_comm l⁻¹ (hΛ_le (Λ.inv_mem hl)) u⁻¹ (hU_le (U₀.inv_mem hu))
        calc x.out = (l * u)⁻¹ * (l * u * x.out * k) * k⁻¹ := by group
          _ = u⁻¹ * l⁻¹ * rep i * k⁻¹ := by rw [← heq]; group
          _ = l⁻¹ * (u⁻¹ * rep i) * k⁻¹ := by rw [← hcomm]; group⟩
  let fwd : (Σ i : I, U₀ ⧸ (H (rep i)).subgroupOf U₀) →
      DoubleCoset.Quotient (Λ : Set G) (K : Set G) :=
    fun ⟨i, r⟩ ↦ (fibEquiv i r).1
  have hfwd_inj : Function.Injective fwd := by
    rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ h
    have hp : eqv_I i₁ = eqv_I i₂ :=
      (fibEquiv i₁ r₁).2.symm.trans ((congrArg p h).trans (fibEquiv i₂ r₂).2)
    obtain rfl : i₁ = i₂ := eqv_I.injective hp
    exact congrArg (Sigma.mk i₁) ((fibEquiv i₁).injective (Subtype.ext h))
  have hfwd_surj : Function.Surjective fwd := fun x ↦ by
    let i := eqv_I.symm (p x)
    obtain ⟨r, hr⟩ := (fibEquiv i).surjective ⟨x, (eqv_I.apply_symm_apply (p x)).symm⟩
    exact ⟨⟨i, r⟩, congrArg Subtype.val hr⟩
  let e_all : (Σ i : I, U₀ ⧸ (H (rep i)).subgroupOf U₀) ≃
      DoubleCoset.Quotient (Λ : Set G) (K : Set G) :=
    Equiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩
  have hval (pr : Σ i : I, U₀ ⧸ (H (rep i)).subgroupOf U₀) :
      f (e_all pr).out = f (pr.2.out.1 * rep pr.1) := by
    obtain ⟨i, r⟩ := pr
    apply hf_inv
    have h1 : DoubleCoset.mk Λ K (e_all ⟨i, r⟩).out = e_all ⟨i, r⟩ := Quotient.out_eq _
    rw [h1]
    change (fibEquiv i r).1 = DoubleCoset.mk Λ K (r.out.1 * rep i)
    conv_lhs => rw [← Quotient.out_eq r]
    rfl
  have h_pr_fin : {pr : Σ i : I, U₀ ⧸ (H (rep i)).subgroupOf U₀ |
      f (pr.2.out.1 * rep pr.1) ≠ 0}.Finite := by
    let F_fin : Finset (Σ i : I, U₀ ⧸ (H (rep i)).subgroupOf U₀) :=
      h_vanish.toFinset.sigma fun i ↦ @Finset.univ _ (Fintype.ofFinite _)
    refine F_fin.finite_toSet.subset fun ⟨i, r⟩ hne ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_sigma, h_vanish.mem_toFinset, Finset.mem_univ, and_true,
      F_fin]
    exact ⟨r, hne⟩
  have hf_fin : {x : DoubleCoset.Quotient (Λ : Set G) (K : Set G) | f x.out ≠ 0}.Finite := by
    have himg : {x : DoubleCoset.Quotient (Λ : Set G) (K : Set G) | f x.out ≠ 0} =
        e_all '' {pr : Σ i : I, U₀ ⧸ (H (rep i)).subgroupOf U₀ | f (pr.2.out.1 * rep pr.1) ≠ 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hx
        refine ⟨e_all.symm x, ?_, e_all.apply_symm_apply x⟩
        have heq := hval (e_all.symm x)
        rw [e_all.apply_symm_apply] at heq
        rwa [← heq]
      · rintro ⟨⟨i, r⟩, hne, rfl⟩
        rw [hval ⟨i, r⟩]
        exact hne
    rw [himg]
    exact h_pr_fin.image e_all
  refine ⟨hf_fin, ?_⟩
  have hf_summable : Summable (fun x : DoubleCoset.Quotient (Λ : Set G) (K : Set G) ↦ f x.out) :=
    summable_of_ne_finset_zero (s := hf_fin.toFinset) fun x hx ↦
      by_contra fun hne ↦ hx (hf_fin.mem_toFinset.mpr hne)
  have hf_sigma_summable : Summable (fun pr : Σ i : I, U₀ ⧸ (H (rep i)).subgroupOf U₀ ↦
      f (e_all pr).out) :=
    (Equiv.summable_iff e_all).mpr hf_summable
  have hf_const_summable : Summable (fun pr : Σ i : I, U₀ ⧸ (H (rep i)).subgroupOf U₀ ↦
      f (pr.2.out.1 * rep pr.1)) :=
    hf_sigma_summable.congr hval
  rw [← Equiv.tsum_eq e_all (fun x ↦ f x.out),
    tsum_congr hval, hf_const_summable.tsum_sigma']
  intro i
  let _ : Fintype (U₀ ⧸ (H (rep i)).subgroupOf U₀) := Fintype.ofFinite _
  exact summable_of_ne_finset_zero (s := Finset.univ) fun x hx ↦ (hx (Finset.mem_univ x)).elim

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
