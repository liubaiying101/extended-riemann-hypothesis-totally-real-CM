module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeEigen
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTrace
public import Lib.HilbertGalois.Quaternion.SplitQuadExtension
public import Lib.HilbertGalois.Quaternion.SplitQuadExtensionSq
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsRamProj
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.HilbertModularForms.FiniteDim.FiniteDimensional
import Lib.HilbertModularForms.Hecke.Commutative
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Split totally real quadratic base change

Combines `exists_splittingPrime_over_field_sq`, `charOnIdeal_quadExtChar_of_split`,
`trace_quadBaseChange_word_eq`, `exists_joint_eigenvector_of_twisted_trace_eq`, and
`exists_split_eigenvector_of_sym_gens` to prove `QuaternionJLProp.split_quadratic_baseChange`.
-/

@[expose] public section
noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped NumberField nonZeroDivisors Matrix Lib.HilbertGalois

namespace Lib.HilbertGalois

private lemma q_eq_below_of_comap_ne (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (w : New.FinPlace (quadExtField F d))
    (hne : New.FinPlace.comap (quadExtGalAut F d).toRingHom w ≠ w) :
    w.q = (w.below F).q := by
  let F₀ := quadExtField F d
  have : IsGalois F F₀ := isGalois_quadExtField F d
  let v := w.below F
  let w' := New.FinPlace.comap (quadExtGalAut F d).toRingHom w
  have hw'b : w'.below F = v := below_comap_quadExtGalAut F w
  have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w
  rw [h2] at hmul
  have hfin : {u : New.FinPlace F₀ | u.below F = v}.Finite :=
    Set.finite_of_ncard_ne_zero (fun h0 ↦ by rw [h0, zero_mul] at hmul; omega)
  have hcard_ge : 2 ≤ {u : New.FinPlace F₀ | u.below F = v}.ncard := by
    have hsub : ({w, w'} : Set (New.FinPlace F₀)) ⊆ {u | u.below F = v} := by
      rintro u (rfl | rfl)
      · exact rfl
      · exact hw'b
    exact (Set.ncard_pair hne.symm) ▸ Set.ncard_le_ncard hsub hfin
  have hpos : 0 < w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) :=
    Nat.pos_of_ne_zero (fun h0 ↦ by rw [h0, mul_zero] at hmul; omega)
  have hef : w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) = 1 := by nlinarith
  have hf1 : w.asIdeal.inertiaDeg (𝓞 F) = 1 := Nat.eq_one_of_mul_eq_one_left hef
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hpow := Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal
  rw [hf1, pow_one] at hpow
  exact hpow.symm

private lemma comap_ne_of_exists_two (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {v : New.FinPlace F} {u₁ u₂ : New.FinPlace (quadExtField F d)}
    (hne : u₁ ≠ u₂) (hu₁ : u₁.below F = v) (hu₂ : u₂.below F = v)
    (huσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom u₁ = u₂)
    (w : New.FinPlace (quadExtField F d)) (hw : w.below F = v) :
    New.FinPlace.comap (quadExtGalAut F d).toRingHom w ≠ w := by
  let F₀ := quadExtField F d
  have : IsGalois F F₀ := isGalois_quadExtField F d
  have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w
  rw [hw, h2] at hmul
  have hfin : {u : New.FinPlace F₀ | u.below F = v}.Finite :=
    Set.finite_of_ncard_ne_zero (fun h0 ↦ by rw [h0, zero_mul] at hmul; omega)
  have hpos : 0 < w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) :=
    Nat.pos_of_ne_zero (fun h0 ↦ by rw [h0, mul_zero] at hmul; omega)
  have hcard_le : {u : New.FinPlace F₀ | u.below F = v}.ncard ≤ 2 := by nlinarith
  have hsub : ({u₁, u₂} : Set (New.FinPlace F₀)) ⊆ {u | u.below F = v} := by
    rintro u (rfl | rfl)
    · exact hu₁
    · exact hu₂
  have heq_set : ({u₁, u₂} : Set (New.FinPlace F₀)) = {u | u.below F = v} :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hne]; exact hcard_le) hfin
  have hw_mem : w ∈ ({u₁, u₂} : Set (New.FinPlace F₀)) := heq_set ▸ hw
  rcases hw_mem with rfl | rfl
  · rw [huσ]; exact hne.symm
  · rw [show New.FinPlace.comap (quadExtGalAut F d).toRingHom w = u₁ from by
      rw [← huσ, comap_quadExtGalAut_sq F hσ u₁]]
    exact hne

private lemma below_not_dvd_of_not_dvd_quadExtLevel
    (F : Type) [Field F] [NumberField F] [Algebra F New.Ω] (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (w : New.FinPlace (quadExtField F d)) (hw : ¬ w.asIdeal ∣ (quadExtLevel F d 𝔫).1) :
    ¬ (w.below F).asIdeal ∣ 𝔫.1 := fun hdvd ↦
  hw (Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr (Ideal.dvd_iff_le.mp hdvd)))

private lemma charOnIdeal_map_units {F : Type} [Field F] [NumberField F]
    {A B : Type*} [CommRing A] [CommRing B] (ι : A →+* B) {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (𝔞 : Ideal (𝓞 F)) :
    ι (charOnIdeal ψ 𝔞) = charOnIdeal ((Units.map ι.toMonoidHom).comp ψ) 𝔞 := by
  classical
  unfold charOnIdeal
  split_ifs <;> simp

/-- Exact discharge of Field 4 (`split_quadratic_baseChange`) of frozen `QuaternionJLProp`. -/
theorem split_quadratic_baseChange_impl
    (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (hF : 2 ≤ Module.finrank ℚ F)
    (k : ℕ) (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hℓ : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1)
    (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (ι : O' →+* ℂ) (hι : Function.Injective ι)
    (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ)
    (f : AdelicFn F)
    (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ))
    (hf0 : f ≠ 0)
    (a α : HeightOneSpectrum (𝓞 F) → O')
    (ha : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f)
    (hα : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
      heckeU (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (α v) • f)
    (hα_unit : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → IsUnit (α v))
    (S : Finset (New.FinPlace F)) :
    ∃ (F₀ : Type) (_ : Field F₀) (_ : NumberField F₀) (_ : NumberField.IsTotallyReal F₀)
      (_ : Algebra F F₀) (_ : Algebra F₀ New.Ω) (_ : IsScalarTower F F₀ New.Ω)
      (𝔫₀ : (Ideal (𝓞 F₀))⁰)
      (ψ₀ : NarrowRayClassGroup 𝔫₀ →* O'ˣ)
      (f₀ : AdelicFn F₀)
      (a₀ α₀ : HeightOneSpectrum (𝓞 F₀) → O'),
      Module.finrank F F₀ = 2 ∧
      (∀ v : New.FinPlace F, (ℓ : 𝓞 F) ∈ v.asIdeal ∨ v ∈ S →
        (∃ w₁ w₂ : New.FinPlace F₀, w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v) ∧
        (∀ w : New.FinPlace F₀, w.below F = v → w.q = v.q)) ∧
      (∃ (q₀ : New.FinPlace F) (A : New.ClosurePlace),
        q₀ ∉ S ∧ (ℓ : 𝓞 F) ∉ q₀.asIdeal ∧ ¬ q₀.asIdeal ∣ 𝔫.1 ∧
        New.IsPlaceOver A q₀ ∧
        ∃ s ∈ New.inertiaGroup Gal(New.Ω/F) A,
          ∃ x : F₀, s (algebraMap F₀ New.Ω x) ≠ algebraMap F₀ New.Ω x) ∧
      (∀ w : HeightOneSpectrum (𝓞 F₀), (ℓ : 𝓞 F₀) ∈ w.asIdeal → w.asIdeal ∣ 𝔫₀.1) ∧
      (∀ w : New.FinPlace F₀, ¬ (w.below F).asIdeal ∣ 𝔫.1 → w.q = (w.below F).q →
        ¬ w.asIdeal ∣ 𝔫₀.1) ∧
      f₀ ∈ CuspFormsChar (k : ℤ) 𝔫₀ ((Units.map ι.toMonoidHom).comp ψ₀) ∧
      f₀ ≠ 0 ∧
      (∀ w : HeightOneSpectrum (𝓞 F₀), ¬ w.asIdeal ∣ 𝔫₀.1 →
        heckeT (k : ℤ) 𝔫₀ (primeIdeal0 w) f₀ = ι (a₀ w) • f₀) ∧
      (∀ w : HeightOneSpectrum (𝓞 F₀), (ℓ : 𝓞 F₀) ∈ w.asIdeal →
        heckeU (k : ℤ) 𝔫₀ (primeIdeal0 w) f₀ = ι (α₀ w) • f₀) ∧
      (∀ w : New.FinPlace F₀, (ℓ : 𝓞 F₀) ∈ w.asIdeal → α₀ w = α (w.below F)) ∧
      (∀ w : New.FinPlace F₀, ¬ w.asIdeal ∣ 𝔫₀.1 → ¬ (w.below F).asIdeal ∣ 𝔫.1 →
        w.q = (w.below F).q →
        a₀ w = a (w.below F) ∧
        charOnIdeal ψ₀ w.asIdeal = charOnIdeal ψ (w.below F).asIdeal) := by
  classical
  obtain ⟨d, hd, hd8, hTR₀, h2, hσ, hsplit, ⟨q₀, A, hq₀S, hq₀ℓ, hq₀n, hAq₀, hs⟩, hunit⟩ :=
    exists_splittingPrime_over_field_sq F ℓ 𝔫 S
  let F₀ := quadExtField F d
  let 𝔫₀ := quadExtLevel F d 𝔫
  let ψ₀ := quadExtChar F d 𝔫 ψ
  let χ : NarrowRayClassGroup 𝔫 →* ℂˣ := (Units.map ι.toMonoidHom).comp ψ
  let χ₀ : NarrowRayClassGroup 𝔫₀ →* ℂˣ := quadExtChar F d 𝔫 χ
  have hχ₀_eq : (Units.map ι.toMonoidHom).comp ψ₀ = χ₀ := rfl
  let v_ℓ := New.ratPlace (Fact.out : ℓ.Prime)
  obtain ⟨v₀_id, hv₀_p, hv₀_lo⟩ := (inferInstance : Nonempty (v_ℓ.asIdeal.primesOver (𝓞 F)))
  let v₀ : New.FinPlace F := ⟨v₀_id, hv₀_p, Ideal.ne_bot_of_liesOver_of_ne_bot v_ℓ.ne_bot _⟩
  have hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal := by
    have := Ideal.mem_map_of_mem (algebraMap (𝓞 ℚ) (𝓞 F))
      (Ideal.mem_span_singleton_self (ℓ : 𝓞 ℚ))
    rw [map_natCast] at this
    exact Ideal.map_le_iff_le_comap.mpr (le_of_eq hv₀_lo.over) this
  have hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k := fun ε hεK ↦ Or.inl <| by
    by_contra hneg; push Not at hneg
    have hnorm : Algebra.norm ℚ ((ε : 𝓞 F) : F) = -1 := by
      have h1 : (Algebra.norm ℚ ((ε : 𝓞 F) : F) : ℚ) = (Algebra.norm ℤ (ε : 𝓞 F) : ℚ) := by
        exact_mod_cast (Algebra.coe_norm_int (K := F) (ε : 𝓞 F)).symm
      rcases Int.isUnit_iff.mp ((Units.isUnit ε).map (Algebra.norm ℤ)) with h2 | h2 <;> [linarith [show Algebra.norm ℚ ((ε : 𝓞 F) : F) = 1 by rw [h1, h2]; norm_num]; (rw [h1, h2]; norm_num)]
    let εF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom ε; let γ : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) εF
    have hγ_det : (γ : Matrix (Fin 2) (Fin 2) F).det = ((ε : 𝓞 F) : F) ^ 2 := by simp [γ, εF, Matrix.GeneralLinearGroup.coe_scalar, sq]
    have hγ_plus : γ ∈ GL2Plus F := by
      rw [mem_GL2Plus_iff, NumberField.isTotallyPositive_iff]; intro τ _; change 0 < realEmb τ (γ : Matrix (Fin 2) (Fin 2) F).det
      rw [hγ_det, map_pow]; exact sq_pos_of_ne_zero ((map_ne_zero _).mpr (by exact_mod_cast ε.ne_zero))
    have hγ_K1 : diagEmb γ ∈ K1 𝔫 := by
      have hsc : diagEmb γ = scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) := by
        apply Units.ext; apply Matrix.ext; intro i j
        change (algebraMap F (New.𝔸f F)) ((γ : Matrix (Fin 2) (Fin 2) F) i j) =
          (scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) i j
        fin_cases i <;> fin_cases j <;>
          simp [γ, εF, scalarGL, Matrix.GeneralLinearGroup.coe_scalar, ← IsScalarTower.algebraMap_apply (𝓞 F) F (New.𝔸f F)]
      rwa [hsc]
    have hsmul (z : HilbertHalfSpace F) : γ • z = z := by
      ext τ; have ha : realEmb τ ((ε : 𝓞 F) : F) ≠ 0 := (map_ne_zero _).mpr (by exact_mod_cast ε.ne_zero)
      have hdet : 0 < ((toGLReal τ γ).det : ℝ) := by change 0 < ((realEmb τ).mapMatrix (γ : Matrix (Fin 2) (Fin 2) F)).det; rw [← RingHom.map_det, hγ_det, map_pow]; exact sq_pos_of_ne_zero ha
      change ((toGLReal τ γ • z τ : UpperHalfPlane) : ℂ) = (z τ : ℂ); rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
      simp [UpperHalfPlane.num, UpperHalfPlane.denom, γ, εF, toGLReal, Matrix.GeneralLinearGroup.coe_scalar, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ha)]
    refine hf0 (funext fun z ↦ funext fun g ↦ ?_)
    have hfC := CuspFormsChar_le_CuspForms (k : ℤ) 𝔫 χ hf; have haut := congr_fun (mem_automorphicSubmodule_iff.mp hfC.1.1.1.1 γ hγ_plus g) z
    have hcomm : diagEmb γ * g = g * diagEmb γ := by apply Units.ext; ext i j; simp [γ, diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    have hinv : f z (diagEmb γ * g) = f z g := by rw [hcomm]; exact mem_invariantSubmodule_iff.mp hfC.1.1.1.2 _ hγ_K1 z g
    simp only [slash, hsmul, hinv] at haut
    have hdetN : detNormFactor (k : ℤ) γ = 1 := by have hdet' : (γ.det : F) = ((ε : 𝓞 F) : F) ^ 2 := hγ_det; simp only [detNormFactor, hdet', map_pow, hnorm]; norm_num
    have hprod : ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-(k : ℤ)) = -1 := by
      have hden (w : InfinitePlace F) : UpperHalfPlane.denom (toGLReal w γ) (z w) = (realEmb w ((ε : 𝓞 F) : F) : ℂ) := by simp [UpperHalfPlane.denom, γ, εF, toGLReal, Matrix.GeneralLinearGroup.coe_scalar]
      simp_rw [hden]; rw [Finset.prod_zpow, ← Complex.ofReal_prod, prod_realEmb_eq_norm, hnorm]
      have hneg1 : (((-1 : ℚ) : ℝ) : ℂ) ^ (k : ℤ) = -1 := by rw [Rat.cast_neg, Rat.cast_one, Complex.ofReal_neg, Complex.ofReal_one, zpow_natCast]; exact hk_odd.neg_one_pow
      rw [zpow_neg, hneg1, inv_neg, inv_one]
    rw [automorphyFactor, hdetN, hprod, one_mul, neg_one_mul] at haut
    exact (mul_eq_zero.mp (show (2 : ℂ) * f z g = 0 by linear_combination -haut)).resolve_left two_ne_zero
  obtain ⟨⟨w₁₀, w₂₀, hw₀_ne, hw₁₀, hw₂₀, hw₀σ⟩, hw₀q⟩ := hsplit v₀ (Or.inl hv₀)
  obtain ⟨V, hV_fd, opDown, opUp, c_bc, hc_bc, hCV, hopDown, hopUp, hopDown_comm, hopUp_comm, hσ_comm, h_tr⟩ :=
    trace_quadBaseChange_word_eq F hF ℓ d k hd hd8 h2 hσ hk_odd hk3 𝔫 hZ hℓ
      (fun ε _ v hv ↦ hunit ε v hv) (fun v hv ↦ (hsplit v (Or.inr (Or.inr hv))).1) χ v₀ hv₀ w₁₀ w₂₀ hw₀_ne hw₁₀ hw₂₀ hw₀σ
      (hw₀q w₁₀ hw₁₀) (hw₀q w₂₀ hw₂₀)
  let I := {g : QuadBCGen F d ℓ 𝔫 // g.IsValid}
  let g₀ : I := ⟨.splitUMul v₀ hv₀ w₁₀ w₂₀,
    ⟨hw₀_ne, hw₁₀, hw₂₀, hw₀σ, hw₀q w₁₀ hw₁₀, hw₀q w₂₀ hw₂₀⟩⟩
  let θ : I → ℂ := fun g ↦
    match g.1 with
    | .splitTAdd v _ _ _ => 2 * ι (a v)
    | .splitTMul v _ _ _ => ι (a v) ^ 2
    | .splitUAdd v _ _ _ => 2 * ι (α v)
    | .splitUMul v _ _ _ => ι (α v) ^ 2
    | .nonSplitT w _ =>
      let v := w.below F
      if w.q = v.q then ι (a v)
      else ι (a v) ^ 2 - 2 * charOnIdeal χ v.asIdeal * (v.q : ℂ) ^ (k - 1)
  have hθ_g₀ : θ g₀ ≠ 0 := by
    change ι (α v₀) ^ 2 ≠ 0
    exact pow_ne_zero 2 fun h ↦ (hα_unit v₀ hv₀).ne_zero (hι (h.trans (map_zero ι).symm))
  have hf_eig : ∀ g : I, opDown g ⟨f, hCV hf⟩ = θ g • ⟨f, hCV hf⟩ := fun g ↦ by
    apply Subtype.ext
    rw [hopDown g ⟨f, hCV hf⟩ hf]
    change quadBCGenOpDown F d ℓ k 𝔫 χ g.1 f = θ g • f
    rcases g with ⟨g, hg⟩
    cases g with
    | splitTAdd v hv w₁ w₂ =>
      simp [quadBCGenOpDown, θ, ha v hv, mul_smul]
    | splitTMul v hv w₁ w₂ =>
      simp [quadBCGenOpDown, θ, ha v hv, map_smul, smul_smul, sq]
    | splitUAdd v hv w₁ w₂ =>
      simp [quadBCGenOpDown, θ, hα v hv, mul_smul]
    | splitUMul v hv w₁ w₂ =>
      simp [quadBCGenOpDown, θ, hα v hv, map_smul, smul_smul, sq]
    | nonSplitT w hw =>
      have hbv := below_not_dvd_of_not_dvd_quadExtLevel F d 𝔫 w hw
      dsimp only [quadBCGenOpDown, θ]
      split_ifs with hq
      · exact ha (w.below F) hbv
      · simp [ha (w.below F) hbv, map_smul, smul_smul, sq, sub_smul]
  obtain ⟨y, hy0, hy_eig⟩ := exists_joint_eigenvector_of_twisted_trace_eq
    hopDown_comm hopUp_comm hσ_comm θ g₀ hθ_g₀ c_bc hc_bc h_tr
    ⟨⟨f, hCV hf⟩, fun h ↦ hf0 (congrArg Subtype.val h), hf_eig⟩
  let V' := CuspFormsChar (k : ℤ) 𝔫₀ χ₀
  let W : Submodule ℂ V' := ⨅ g : I, LinearMap.ker (opUp g - θ g • 1)
  have hmem_W : ∀ z : V', z ∈ W ↔ ∀ g : I, opUp g z = θ g • z := fun z ↦ by
    simp [W, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]
  have hyW : y ∈ W := (hmem_W y).mpr hy_eig
  have : Nontrivial W := ⟨⟨⟨y, hyW⟩, 0, fun h ↦ hy0 (congrArg Subtype.val h)⟩⟩
  let T_up (u : HeightOneSpectrum (𝓞 F₀)) : Module.End ℂ V' :=
    { toFun := fun z ↦ ⟨heckeT (k : ℤ) 𝔫₀ (primeIdeal0 u) z.1, heckeT_mem_CuspFormsChar z.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  have hT_up_comm (u₁ u₂ : HeightOneSpectrum (𝓞 F₀)) : Commute (T_up u₁) (T_up u₂) :=
    LinearMap.ext fun z ↦ Subtype.ext (heckeT_comm_on_ModularFormsChar u₁.isPrime u₂.isPrime z.2.1)
  have hT_opUp_comm (u : HeightOneSpectrum (𝓞 F₀)) (g : I) : Commute (T_up u) (opUp g) := by
    apply LinearMap.ext; intro z; apply Subtype.ext
    change heckeT (k : ℤ) 𝔫₀ (primeIdeal0 u) (opUp g z).1 = (opUp g (T_up u z)).1
    rw [hopUp g z, hopUp g (T_up u z)]
    cases g.1 with
    | splitTAdd _ _ w₁ w₂ | splitUAdd _ _ w₁ w₂ =>
      simp only [quadBCGenOpUp, LinearMap.add_apply, map_add, T_up, LinearMap.coe_mk, AddHom.coe_mk]
      exact congrArg₂ (· + ·) (heckeT_comm_on_ModularFormsChar u.isPrime w₁.isPrime z.2.1)
        (heckeT_comm_on_ModularFormsChar u.isPrime w₂.isPrime z.2.1)
    | splitTMul _ _ w₁ w₂ | splitUMul _ _ w₁ w₂ =>
      simp only [quadBCGenOpUp, LinearMap.comp_apply, T_up, LinearMap.coe_mk, AddHom.coe_mk]
      rw [heckeT_comm_on_ModularFormsChar u.isPrime w₁.isPrime (heckeT_mem_CuspFormsChar z.2).1]
      congr 1
      exact heckeT_comm_on_ModularFormsChar u.isPrime w₂.isPrime z.2.1
    | nonSplitT w _ =>
      simp only [quadBCGenOpUp, T_up, LinearMap.coe_mk, AddHom.coe_mk]
      exact heckeT_comm_on_ModularFormsChar u.isPrime w.isPrime z.2.1
  have hT_stab (u : HeightOneSpectrum (𝓞 F₀)) : ∀ z ∈ W, T_up u z ∈ W := fun z hz ↦
    (hmem_W _).mpr fun g ↦ by
      rw [← mul_apply_eq_comp, ← (hT_opUp_comm u g).eq, mul_apply_eq_comp,
        (hmem_W z).mp hz g, map_smul]
  let T_W (u : HeightOneSpectrum (𝓞 F₀)) : Module.End ℂ W := (T_up u).restrict (hT_stab u)
  have hT_W_comm (u₁ u₂ : HeightOneSpectrum (𝓞 F₀)) : Commute (T_W u₁) (T_W u₂) :=
    LinearMap.ext fun z ↦ Subtype.ext (LinearMap.congr_fun (hT_up_comm u₁ u₂).eq z.1)
  let J := {w : New.FinPlace F₀ //
      ¬ w.asIdeal ∣ 𝔫₀.1 ∧ New.FinPlace.comap (quadExtGalAut F d).toRingHom w ≠ w} ⊕
    {w : New.FinPlace F₀ // (ℓ : 𝓞 F₀) ∈ w.asIdeal}
  let X : J → Module.End ℂ W := fun j ↦ match j with
    | .inl w => T_W w.1
    | .inr w => T_W w.1
  let Y : J → Module.End ℂ W := fun j ↦ match j with
    | .inl w => T_W (New.FinPlace.comap (quadExtGalAut F d).toRingHom w.1)
    | .inr w => T_W (New.FinPlace.comap (quadExtGalAut F d).toRingHom w.1)
  let aJ : J → ℂ := fun j ↦ match j with
    | .inl w => ι (a (w.1.below F))
    | .inr w => ι (α (w.1.below F))
  have hJ_valid : ∀ j : J,
      ∃ g_add g_mul : I,
        (∀ z : W, ((X j + Y j) z).1 = opUp g_add z.1) ∧
        (∀ z : W, ((X j * Y j) z).1 = opUp g_mul z.1) ∧
        θ g_add = 2 * aJ j ∧ θ g_mul = aJ j ^ 2 := by
    rintro (⟨w, hw_ndvd, hw_ne⟩ | ⟨w, hw_ell⟩)
    · let v := w.below F
      have hv := below_not_dvd_of_not_dvd_quadExtLevel F d 𝔫 w hw_ndvd
      let w₂ := New.FinPlace.comap (quadExtGalAut F d).toRingHom w
      have hw₂b : w₂.below F = v := below_comap_quadExtGalAut F w
      have hwq : w.q = v.q := q_eq_below_of_comap_ne F h2 w hw_ne
      have hw₂ne : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₂ ≠ w₂ := by
        rw [comap_quadExtGalAut_sq F hσ w]; exact hw_ne.symm
      have hw₂q : w₂.q = v.q := by rw [← hw₂b]; exact q_eq_below_of_comap_ne F h2 w₂ hw₂ne
      refine ⟨⟨.splitTAdd v hv w w₂, ⟨hw_ne.symm, rfl, hw₂b, rfl, hwq, hw₂q⟩⟩,
        ⟨.splitTMul v hv w w₂, ⟨hw_ne.symm, rfl, hw₂b, rfl, hwq, hw₂q⟩⟩,
        fun z ↦ Subtype.ext (by rw [hopUp]; rfl),
        fun z ↦ Subtype.ext (by rw [hopUp]; rfl), rfl, rfl⟩
    · let v := w.below F
      have hv : (ℓ : 𝓞 F) ∈ v.asIdeal := by
        change algebraMap (𝓞 F) (𝓞 F₀) (ℓ : 𝓞 F) ∈ w.asIdeal; simpa using hw_ell
      obtain ⟨⟨u₁, u₂, hu_ne, hu₁, hu₂, huσ⟩, huq⟩ := hsplit v (Or.inl hv)
      let w₂ := New.FinPlace.comap (quadExtGalAut F d).toRingHom w
      have hw_ne : w₂ ≠ w := comap_ne_of_exists_two F h2 hσ hu_ne hu₁ hu₂ huσ w rfl
      have hw₂b : w₂.below F = v := below_comap_quadExtGalAut F w
      refine ⟨⟨.splitUAdd v hv w w₂, ⟨hw_ne.symm, rfl, hw₂b, rfl, huq w rfl, huq w₂ hw₂b⟩⟩,
        ⟨.splitUMul v hv w w₂, ⟨hw_ne.symm, rfl, hw₂b, rfl, huq w rfl, huq w₂ hw₂b⟩⟩,
        fun z ↦ Subtype.ext (by rw [hopUp]; rfl),
        fun z ↦ Subtype.ext (by rw [hopUp]; rfl), rfl, rfl⟩
  have hadd : ∀ j : J, X j + Y j = (2 * aJ j) • (1 : Module.End ℂ W) := fun j ↦ by
    obtain ⟨g_add, _, h_add, _, hθa, _⟩ := hJ_valid j
    refine LinearMap.ext fun z ↦ Subtype.ext ?_
    rw [h_add z, (hmem_W z.1).mp z.2 g_add, hθa]; rfl
  have hmul : ∀ j : J, X j * Y j = (aJ j ^ 2) • (1 : Module.End ℂ W) := fun j ↦ by
    obtain ⟨_, g_mul, _, h_mul, _, hθm⟩ := hJ_valid j
    refine LinearMap.ext fun z ↦ Subtype.ext ?_
    rw [h_mul z, (hmem_W z.1).mp z.2 g_mul, hθm]; rfl
  obtain ⟨z₀, hz₀_ne, hz₀X, _, _⟩ := exists_split_eigenvector_of_sym_gens X Y
    (fun _ : Empty ↦ (1 : Module.End ℂ W))
    (fun j₁ j₂ ↦ by cases j₁ <;> cases j₂ <;> exact hT_W_comm _ _)
    (fun j₁ j₂ ↦ by cases j₁ <;> cases j₂ <;> exact hT_W_comm _ _)
    (fun j₁ j₂ ↦ by cases j₁ <;> cases j₂ <;> exact hT_W_comm _ _)
    (fun _ k ↦ k.elim) (fun _ k ↦ k.elim) aJ (fun k ↦ k.elim) hadd hmul (fun k ↦ k.elim)
  let a₀ : New.FinPlace F₀ → O' := fun w ↦
    if w.q = (w.below F).q then a (w.below F)
    else a (w.below F) ^ 2 -
      2 * charOnIdeal ψ (w.below F).asIdeal * ((w.below F).q : O') ^ (k - 1)
  let α₀ : New.FinPlace F₀ → O' := fun w ↦ α (w.below F)
  refine ⟨F₀, inferInstance, inferInstance, hTR₀, inferInstance, inferInstance, inferInstance,
    𝔫₀, ψ₀, z₀.1.1, a₀, α₀, h2,
    fun v hv ↦ by
      obtain ⟨⟨w₁, w₂, hne, hb₁, hb₂, _⟩, hq⟩ := hsplit v (hv.elim Or.inl (Or.inr ∘ Or.inl))
      exact ⟨⟨w₁, w₂, hne, hb₁, hb₂⟩, hq⟩,
    ⟨q₀, A, hq₀S, hq₀ℓ, hq₀n, hAq₀, hs⟩,
    quadExtLevel_dvd_of_mem F d ℓ 𝔫 hℓ,
    fun w hw _ ↦ quadExtLevel_not_dvd_of_below_not_dvd F d 𝔫 w hw,
    hχ₀_eq ▸ z₀.1.2,
    fun h0 ↦ hz₀_ne (Subtype.ext (Subtype.ext h0)),
    fun (w : New.FinPlace F₀) hw_ndvd ↦ ?_,
    fun w hw_ell ↦ congrArg (fun u : W ↦ u.1.1) (hz₀X (.inr ⟨w, hw_ell⟩)),
    fun _ _ ↦ rfl,
    fun w _ hbv hq ↦ ⟨by simp [a₀, hq], charOnIdeal_quadExtChar_of_split F hd h2 𝔫 ψ w hbv hq⟩⟩
  by_cases hw_split : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w
  · let g : I := ⟨.nonSplitT w hw_ndvd, hw_split⟩
    have hg := congrArg Subtype.val ((hmem_W z₀.1).mp z₀.2 g)
    rw [hopUp g z₀.1] at hg
    change heckeT (k : ℤ) 𝔫₀ (primeIdeal0 w) z₀.1.1 = θ g • z₀.1.1 at hg
    rw [hg]; congr 1
    dsimp only [θ, g, a₀]
    split_ifs with hq
    · rfl
    · simp only [map_sub, map_pow, map_mul, map_ofNat, map_natCast,
        charOnIdeal_map_units ι ψ (w.below F).asIdeal, χ]
      rfl
  · have hq : w.q = (w.below F).q := q_eq_below_of_comap_ne F h2 w hw_split
    have hX := congrArg (fun u : W ↦ u.1.1) (hz₀X (.inl ⟨w, hw_ndvd, hw_split⟩))
    simpa [X, T_W, T_up, aJ, a₀, hq] using hX

end Lib.HilbertGalois
