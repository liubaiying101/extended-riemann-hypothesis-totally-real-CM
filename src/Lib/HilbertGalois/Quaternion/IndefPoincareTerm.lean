module

public import Lib.HilbertGalois.Quaternion.IndefWeightBasis
import Lib.HilbertGalois.Quaternion.DefiniteStab
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Lib.HilbertGalois.Quaternion.IndefPeterssonInner
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

def doubleCosetEquivIndef (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) :
    (D.QuatAdelic ⧸ K) ≃
      Σ q'' : IndefDoubleCoset D τ₀ K, D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out :=
  (Equiv.ofBijective
    (fun p : Σ q'' : IndefDoubleCoset D τ₀ K, D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out ↦
      (QuotientGroup.mk (D.diagEmb p.2.out.1 * p.1.out) : D.QuatAdelic ⧸ K))
    ⟨fun ⟨q₁, δ₁⟩ ⟨q₂, δ₂⟩ h ↦ by
      have hu : (D.diagEmb δ₁.out.1 * q₁.out)⁻¹ * (D.diagEmb δ₂.out.1 * q₂.out) ∈ K :=
        QuotientGroup.eq.mp h
      let k : K := ⟨_, hu⟩
      have hrel : (indefDoubleCosetSetoid D τ₀ K).r q₁.out q₂.out :=
        ⟨δ₂.out⁻¹ * δ₁.out, k, by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, k]
          group⟩
      have hq : q₁ = q₂ := (Quotient.out_eq q₁).symm.trans ((Quotient.sound hrel).trans (Quotient.out_eq q₂))
      subst hq
      have hstab : δ₁.out⁻¹ * δ₂.out ∈ D.indefCosetStab τ₀ K q₁.out := by
        refine ⟨k, hu, Units.ext ?_⟩
        simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
          MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv, k]
        group
      have hδ : δ₁ = δ₂ :=
        (QuotientGroup.out_eq' δ₁).symm.trans ((QuotientGroup.eq.mpr hstab).trans (QuotientGroup.out_eq' δ₂))
      exact Sigma.ext rfl (heq_of_eq hδ),
    fun r ↦ by
      let q'' : IndefDoubleCoset D τ₀ K := Quotient.mk (indefDoubleCosetSetoid D τ₀ K) r.out
      obtain ⟨γ, u, hr⟩ := Quotient.exact (Quotient.out_eq q'')
      let δ : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out := QuotientGroup.mk γ
      obtain ⟨u₀, hu₀⟩ := QuotientGroup.mk_out_eq_mul (D.indefCosetStab τ₀ K q''.out) γ
      obtain ⟨k₀, hk₀, hconj⟩ := u₀.2
      have hconj' : D.diagEmb u₀.1.1 * q''.out = q''.out * k₀ := by
        have h1 : q''.out * k₀ * q''.out⁻¹ = D.diagEmb u₀.1.1 := hconj
        rw [← h1, mul_assoc, inv_mul_cancel, mul_one]
      refine ⟨⟨q'', δ⟩, ?_⟩
      rw [← QuotientGroup.out_eq' r]
      apply QuotientGroup.eq.mpr
      have hmul : (D.diagEmb δ.out.1 * q''.out)⁻¹ * r.out = k₀⁻¹ * (u : D.QuatAdelic) := by
        have hu' : δ.out.1 = γ.1 * u₀.1.1 := congrArg Subtype.val hu₀
        rw [hu', map_mul, mul_assoc, hconj', hr]
        group
      rw [hmul]
      exact K.mul_mem (K.inv_mem hk₀) u.2⟩).symm

lemma doubleCosetEquivIndef_symm_apply (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic)
    (p : Σ q'' : IndefDoubleCoset D τ₀ K, D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q''.out) :
    (doubleCosetEquivIndef D τ₀ K).symm p = QuotientGroup.mk (D.diagEmb p.2.out.1 * p.1.out) :=
  rfl

lemma finite_supp_coset_indef (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (K : Subgroup D.QuatAdelic) {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (q' q'' : D.QuatAdelic) :
    Set.Finite {q₀ : D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q'' |
      φ (q'⁻¹ * D.diagEmb q₀.out.1 * q'') ≠ 0} := by
  let f : (D.plusGroup τ₀ ⧸ D.indefCosetStab τ₀ K q'') → D.QuatAdelic ⧸ K :=
    fun q₀ ↦ QuotientGroup.mk (q'⁻¹ * D.diagEmb q₀.out.1 * q'')
  have hf_inj : Function.Injective f := fun q₁ q₂ h ↦ by
    have hu := QuotientGroup.eq.mp h
    have hmem : q₁.out⁻¹ * q₂.out ∈ D.indefCosetStab τ₀ K q'' := by
      refine ⟨(q'⁻¹ * D.diagEmb q₁.out.1 * q'')⁻¹ * (q'⁻¹ * D.diagEmb q₂.out.1 * q''), hu, Units.ext ?_⟩
      simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
        MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv]
      group
    exact (QuotientGroup.out_eq' q₁).symm.trans ((QuotientGroup.eq.mpr hmem).trans (QuotientGroup.out_eq' q₂))
  refine (hφ.2.2.preimage hf_inj.injOn).subset fun q₀ hq₀ ↦ ?_
  obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul K (q'⁻¹ * D.diagEmb q₀.out.1 * q'')
  change (f q₀).out = _ at hk₀
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq, hk₀, hφ.2.1 k₀ k₀.2] using hq₀

lemma norm_bergmanFactor1D_smul_mul_im (k : ℕ) {g : GL (Fin 2) ℝ} (hg : 0 < (g.det : ℝ))
    (u v : UpperHalfPlane) :
    ‖bergmanFactor1D k (g • u) (g • v)‖ * (g • u).im ^ ((k : ℝ) / 2) *
        (g • v).im ^ ((k : ℝ) / 2) =
      ‖bergmanFactor1D k u v‖ * u.im ^ ((k : ℝ) / 2) * v.im ^ ((k : ℝ) / 2) := by
  have him_half (w : UpperHalfPlane) :
      (g • w).im ^ ((k : ℝ) / 2) =
        (g.det : ℝ) ^ ((k : ℝ) / 2) * w.im ^ ((k : ℝ) / 2) *
          ‖UpperHalfPlane.denom g w‖ ^ (-(k : ℤ)) := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hg, Complex.normSq_eq_norm_sq,
      div_eq_mul_inv, Real.mul_rpow (mul_nonneg hg.le w.im_pos.le) (inv_nonneg.mpr (sq_nonneg _)),
      Real.mul_rpow hg.le w.im_pos.le, Real.inv_rpow (sq_nonneg _),
      ← Real.rpow_natCast ‖UpperHalfPlane.denom g w‖ 2,
      ← Real.rpow_mul (norm_nonneg _), show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by ring,
      ← Real.rpow_neg (norm_nonneg _), ← Int.cast_natCast k, ← Int.cast_neg, Real.rpow_intCast]
  have hsm := congrArg norm (bergmanFactor1D_smul k hg u v)
  simp only [norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hg.le _), norm_zpow] at hsm
  rw [him_half u, him_half v]
  calc ‖bergmanFactor1D k (g • u) (g • v)‖ *
          ((g.det : ℝ) ^ ((k : ℝ) / 2) * u.im ^ ((k : ℝ) / 2) * ‖UpperHalfPlane.denom g u‖ ^ (-(k : ℤ))) *
          ((g.det : ℝ) ^ ((k : ℝ) / 2) * v.im ^ ((k : ℝ) / 2) * ‖UpperHalfPlane.denom g v‖ ^ (-(k : ℤ)))
      = (‖bergmanFactor1D k (g • u) (g • v)‖ *
            ((g.det : ℝ) ^ ((k : ℝ) / 2) * ‖UpperHalfPlane.denom g u‖ ^ (-(k : ℤ))) *
            ((g.det : ℝ) ^ ((k : ℝ) / 2) * ‖UpperHalfPlane.denom g v‖ ^ (-(k : ℤ)))) *
          u.im ^ ((k : ℝ) / 2) * v.im ^ ((k : ℝ) / 2) := by ring
    _ = _ := by rw [hsm]

def poincareRawTerm (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (k₀ : ℤ)
    (φ : D.QuatAdelic → ℂ) (q' q'' : D.QuatAdelic) (z : UpperHalfPlane)
    (α : IndefWeightIdx τ₀ w) (γ : D.plusGroup τ₀) (y : UpperHalfPlane) :
    IndefWeightSpace F τ₀ w :=
  let g_γ := D.toGL2Real τ₀ hsplit γ.1
  let det_γ : ℝ := realEmb τ₀ (D.nrd γ.1.val)
  let c_k : ℂ := (((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ)
  let c : ℂ := ((finIdeleNorm (D.adelicNrd q'') ^ (2 - k₀) : ℝ) : ℂ) *
    conj (φ (q'⁻¹ * D.diagEmb γ.1 * q'') * c_k *
      ((det_γ : ℂ) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1)) *
      conj ((UpperHalfPlane.denom g_γ y) ^ (-(w.k τ₀ : ℤ))) *
      bergmanFactor1D (w.k τ₀) z (g_γ • y) * (indefWeightScale D τ₀ w γ.1 : ℂ))
  c • D.indefWeightRep τ₀ w γ.1⁻¹ (indefWeightBasis D τ₀ w α)

omit [NumberField F] in
lemma toGL2Real_mul_scalar (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (γ : D.Carrierˣ) (r : ℝˣ) (y : UpperHalfPlane) :
    UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ * Matrix.GeneralLinearGroup.scalar (Fin 2) r) y =
      UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ) y * (r : ℂ) := by
  have hdet_r : 0 < ((Matrix.GeneralLinearGroup.scalar (Fin 2) r).det : ℝ) := by
    rw [Matrix.GeneralLinearGroup.det_scalar]
    exact sq_pos_of_ne_zero r.ne_zero
  have hσ_r : UpperHalfPlane.σ (Matrix.GeneralLinearGroup.scalar (Fin 2) r) = .refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left hdet_r]
  have hden_r : UpperHalfPlane.denom (Matrix.GeneralLinearGroup.scalar (Fin 2) r) y = (r : ℂ) := by
    change ((Matrix.diagonal (fun _ : Fin 2 ↦ (r : ℝ)) 1 0 : ℝ) : ℂ) * (y : ℂ) +
      ((Matrix.diagonal (fun _ : Fin 2 ↦ (r : ℝ)) 1 1 : ℝ) : ℂ) = (r : ℂ)
    simp
  rw [UpperHalfPlane.denom_cocycle_σ, hσ_r, ContinuousAlgEquiv.refl_apply,
    UpperHalfPlane.glScalar_smul, hden_r]

lemma poincareRawTerm_mul_center (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (w : QuatWeight F) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (hZ : IndefCentralCompat D τ₀ w K) {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (q' q'' : D.QuatAdelic) (z : UpperHalfPlane) (α : IndefWeightIdx τ₀ w)
    (γ : D.plusGroup τ₀) {a₀ : D.plusGroup τ₀} (ha₀ : a₀ ∈ D.indefCenterUnitsIn τ₀ K)
    (y : UpperHalfPlane) :
    poincareRawTerm D τ₀ hsplit w k₀ φ q' q'' z α (γ * a₀) y =
      poincareRawTerm D τ₀ hsplit w k₀ φ q' q'' z α γ y := by
  obtain ⟨a, ha_eq, haK, _⟩ := indefCenterUnitsIn_props D τ₀ K ha₀ q''
  have ha_real_ne : realEmb τ₀ (a : F) ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  have ha_C_ne : (realEmb τ₀ (a : F) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_real_ne
  let r₀ : ℝˣ := Units.mk0 (realEmb τ₀ (a : F)) ha_real_ne
  have hg_a : D.toGL2Real τ₀ hsplit a₀.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) r₀ := by
    rw [ha_eq]; exact toGL2Real_centerUnits D τ₀ hsplit a
  have hsmul : (D.toGL2Real τ₀ hsplit (γ * a₀).1) • y = (D.toGL2Real τ₀ hsplit γ.1) • y := by
    rw [Subgroup.coe_mul, map_mul, mul_smul, hg_a, UpperHalfPlane.glScalar_smul]
  have hden : UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit (γ * a₀).1) y =
      UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.1) y * (realEmb τ₀ (a : F) : ℂ) := by
    rw [Subgroup.coe_mul, map_mul, hg_a]; exact toGL2Real_mul_scalar D τ₀ hsplit γ.1 r₀ y
  have hnrd_a : D.nrd a₀.1.val = (a : F) ^ 2 := by
    rw [ha_eq]; simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq]
  have hdet_mul : realEmb τ₀ (D.nrd (γ * a₀).1.val) =
      realEmb τ₀ (D.nrd γ.1.val) * (realEmb τ₀ (a : F)) ^ 2 := by
    simp only [Subgroup.coe_mul, Units.val_mul, map_mul, hnrd_a, map_pow]
  have hprod_other : ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, realEmb τ.1 (D.nrd a₀.1.val) =
      (realEmb τ₀ (a : F)) ^ (-2 : ℤ) := by
    have h1 := finIdeleNorm_diagEmb_mul_prod_realEmb D τ₀ hcurve a₀
    rw [finIdeleNorm_adelicNrd_eq_one_of_mem_compact D K hcpt haK, one_mul,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)] at h1
    have hsub : ∏ τ ∈ Finset.univ.erase τ₀, realEmb τ (D.nrd a₀.1.val) =
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, realEmb τ.1 (D.nrd a₀.1.val) :=
      Finset.prod_subtype (Finset.univ.erase τ₀) (p := fun τ ↦ τ ≠ τ₀)
        (fun _ ↦ by simp) fun τ ↦ realEmb τ (D.nrd a₀.1.val)
    rw [hsub] at h1
    rw [eq_inv_of_mul_eq_one_right h1, hnrd_a, map_pow, ← zpow_natCast, ← zpow_neg]; rfl
  have hscale_a : indefWeightScale D τ₀ w a₀.1 = (realEmb τ₀ (a : F)) ^ (4 - 2 * k₀) := by
    have hpos_τ (τ : {τ : InfinitePlace F // τ ≠ τ₀}) : 0 < realEmb τ.1 (D.nrd a₀.1.val) :=
      nrd_pos_of_ramInfPlace D τ.1 (hcurve.2 τ.1 τ.2) a₀.1.ne_zero
    have hprod_zpow : ∀ s : Finset {τ : InfinitePlace F // τ ≠ τ₀},
        (∏ τ ∈ s, |realEmb τ.1 (D.nrd a₀.1.val)| ^ ((2 : ℤ) * w.detPow τ.1 + ((w.k τ.1 : ℤ) - 2))) =
        (∏ τ ∈ s, realEmb τ.1 (D.nrd a₀.1.val)) ^ (k₀ - 2) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert τ t hτ ih =>
        have hpow : (2 : ℤ) * w.detPow τ.1 + ((w.k τ.1 : ℤ) - 2) = k₀ - 2 := by linarith [hconst τ.1]
        rw [Finset.prod_insert hτ, Finset.prod_insert hτ, abs_of_pos (hpos_τ τ), hpow, ih, mul_zpow]
    simp only [indefWeightScale]
    rw [hprod_zpow Finset.univ, hprod_other, ← zpow_mul]
    congr 1; ring
  have hφ_eq : φ (q'⁻¹ * D.diagEmb (γ * a₀).1 * q'') = φ (q'⁻¹ * D.diagEmb γ.1 * q'') := by
    have hcomm : D.diagEmb a₀.1 * q'' = q'' * D.diagEmb a₀.1 :=
      indefCenterUnitsIn_props D τ₀ K ha₀ q'' |>.choose_spec.2.2
    rw [Subgroup.coe_mul, map_mul, mul_assoc, mul_assoc, hcomm, ← mul_assoc, ← mul_assoc, hφ.2.1 _ haK]
  have hZ_inv : D.indefWeightRep τ₀ w a₀.1⁻¹ =
      ((realEmb τ₀ (a : F) : ℂ) ^ (2 * w.detPow τ₀ + (w.k τ₀ : ℤ) - 2)) • LinearMap.id := by
    have ha_in : D.centerUnitsHom a ∈ D.centerUnitsIn K := ha_eq ▸ ha₀
    have ha_inv_in : D.centerUnitsHom a⁻¹ ∈ D.centerUnitsIn K := by
      rw [map_inv]; exact (D.centerUnitsIn K).inv_mem ha_in
    have hZ' := (hZ a⁻¹ ha_inv_in).symm
    have ha_inv_eq : (D.centerUnitsHom a)⁻¹ = a₀.1⁻¹ := by rw [← ha_eq]
    rw [map_inv, ha_inv_eq] at hZ'
    rw [hZ']; congr 1
    rw [show ((a⁻¹ : Fˣ) : F) = (a : F)⁻¹ from (inv_eq_of_mul_eq_one_right a.val_inv).symm]
    simp only [map_inv₀, Complex.ofReal_inv, inv_zpow, ← zpow_neg]
    congr 1; ring
  have hrep_eq : D.indefWeightRep τ₀ w (γ * a₀).1⁻¹ (indefWeightBasis D τ₀ w α) =
      ((realEmb τ₀ (a : F) : ℂ) ^ (2 * w.detPow τ₀ + (w.k τ₀ : ℤ) - 2)) •
        D.indefWeightRep τ₀ w γ.1⁻¹ (indefWeightBasis D τ₀ w α) := by
    rw [Subgroup.coe_mul, mul_inv_rev, map_mul]
    change D.indefWeightRep τ₀ w a₀.1⁻¹ (D.indefWeightRep τ₀ w γ.1⁻¹ (indefWeightBasis D τ₀ w α)) = _
    rw [hZ_inv, LinearMap.smul_apply, LinearMap.id_apply]
  have hpow0 : (realEmb τ₀ (a : F) : ℂ) ^ ((2 : ℤ) * ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1) - (w.k τ₀ : ℤ) +
      (4 - 2 * k₀) + (2 * w.detPow τ₀ + (w.k τ₀ : ℤ) - 2)) = 1 := by
    have hexp : (2 : ℤ) * ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1) - (w.k τ₀ : ℤ) +
        (4 - 2 * k₀) + (2 * w.detPow τ₀ + (w.k τ₀ : ℤ) - 2) = 0 := by linarith [hconst τ₀]
    rw [hexp, zpow_zero]
  dsimp only [poincareRawTerm]
  have hpow_a2 : ((realEmb τ₀ (a : F) : ℂ) ^ 2) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1) =
      (realEmb τ₀ (a : F) : ℂ) ^ ((2 : ℤ) * ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1)) := by
    rw [← zpow_natCast (realEmb τ₀ (a : F) : ℂ) 2, ← zpow_mul]; rfl
  have hconj_neg : conj (((UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.1) y * (realEmb τ₀ (a : F) : ℂ)) ^
      (-(w.k τ₀ : ℤ)))) =
      conj (((UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.1) y) ^ (-(w.k τ₀ : ℤ)))) *
        (realEmb τ₀ (a : F) : ℂ) ^ (-(w.k τ₀ : ℤ)) := by
    simp only [zpow_neg, zpow_natCast, mul_pow, mul_inv, map_mul, map_inv₀, map_pow, Complex.conj_ofReal]
  rw [hrep_eq, hφ_eq, hdet_mul, hden, hsmul, Subgroup.coe_mul, indefWeightScale_mul, hscale_a, smul_smul]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_zpow]
  rw [mul_zpow, hpow_a2, hconj_neg]
  simp only [map_mul, map_zpow₀, Complex.conj_ofReal, Complex.conj_conj]
  calc ((finIdeleNorm (D.adelicNrd q'') : ℝ) : ℂ) ^ (2 - k₀) *
        (conj (φ (q'⁻¹ * D.diagEmb γ.1 * q'')) *
          conj (((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ) *
          ((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1) *
            (realEmb τ₀ (a : F) : ℂ) ^ ((2 : ℤ) * ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1))) *
          ((UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.1) y) ^ (-(w.k τ₀ : ℤ)) *
            (realEmb τ₀ (a : F) : ℂ) ^ (-(w.k τ₀ : ℤ))) *
          conj (bergmanFactor1D (w.k τ₀) z ((D.toGL2Real τ₀ hsplit γ.1) • y)) *
          ((indefWeightScale D τ₀ w γ.1 : ℂ) * (realEmb τ₀ (a : F) : ℂ) ^ (4 - 2 * k₀))) *
        (realEmb τ₀ (a : F) : ℂ) ^ (2 * w.detPow τ₀ + (w.k τ₀ : ℤ) - 2)
      = ((finIdeleNorm (D.adelicNrd q'') : ℝ) : ℂ) ^ (2 - k₀) *
          (conj (φ (q'⁻¹ * D.diagEmb γ.1 * q'')) *
            conj (((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ) *
            (realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1) *
            (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.1) y) ^ (-(w.k τ₀ : ℤ)) *
            conj (bergmanFactor1D (w.k τ₀) z ((D.toGL2Real τ₀ hsplit γ.1) • y)) *
            (indefWeightScale D τ₀ w γ.1 : ℂ)) *
          ((realEmb τ₀ (a : F) : ℂ) ^ ((2 : ℤ) * ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1)) *
            (realEmb τ₀ (a : F) : ℂ) ^ (-(w.k τ₀ : ℤ)) *
            (realEmb τ₀ (a : F) : ℂ) ^ (4 - 2 * k₀) *
            (realEmb τ₀ (a : F) : ℂ) ^ (2 * w.detPow τ₀ + (w.k τ₀ : ℤ) - 2)) := by ring
    _ = _ := by
        rw [← zpow_add₀ ha_C_ne, ← zpow_add₀ ha_C_ne, ← zpow_add₀ ha_C_ne, ← sub_eq_add_neg,
          hpow0, mul_one]

lemma poincareRawTerm_mul_stab (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (w : QuatWeight F) (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (K : Subgroup D.QuatAdelic) (hcpt : IsCompact (K : Set D.QuatAdelic))
    {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ)
    (q' q'' : D.QuatAdelic) (z : UpperHalfPlane) (α : IndefWeightIdx τ₀ w)
    (γ : D.plusGroup τ₀) {δ : D.plusGroup τ₀} (hδ : δ ∈ D.indefCosetStab τ₀ K q'')
    (y : UpperHalfPlane) :
    indefSlash D τ₀ hsplit w δ.1 (fun v ↦ poincareRawTerm D τ₀ hsplit w k₀ φ q' q'' z α γ v) y =
      D.indefWeightRep τ₀ w δ.1 (poincareRawTerm D τ₀ hsplit w k₀ φ q' q'' z α (γ * δ) y) := by
  obtain ⟨u, hu, hconj⟩ := hδ
  have hmul_q : D.diagEmb δ.1 * q'' = q'' * u := by
    have h1 : q'' * u * q''⁻¹ = D.diagEmb δ.1 := hconj
    rw [← h1, mul_assoc, inv_mul_cancel, mul_one]
  have hφ_eq : φ (q'⁻¹ * D.diagEmb (γ * δ).1 * q'') = φ (q'⁻¹ * D.diagEmb γ.1 * q'') := by
    rw [Subgroup.coe_mul, map_mul, mul_assoc, mul_assoc, hmul_q, ← mul_assoc, ← mul_assoc, hφ.2.1 u hu]
  have hdet_δ : 0 < ((D.toGL2Real τ₀ hsplit δ.1).det : ℝ) := toGL2Real_det_pos D τ₀ hsplit δ.2
  have hσ : UpperHalfPlane.σ (D.toGL2Real τ₀ hsplit δ.1) = .refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left hdet_δ]
  have hden : UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit (γ * δ).1) y =
      UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.1)
          (((D.toGL2Real τ₀ hsplit δ.1) • y : UpperHalfPlane) : ℂ) *
        UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit δ.1) y := by
    rw [Subgroup.coe_mul, map_mul, UpperHalfPlane.denom_cocycle_σ, hσ, ContinuousAlgEquiv.refl_apply]
  have hsmul : (D.toGL2Real τ₀ hsplit (γ * δ).1) • y =
      (D.toGL2Real τ₀ hsplit γ.1) • ((D.toGL2Real τ₀ hsplit δ.1) • y) := by
    rw [Subgroup.coe_mul, map_mul, mul_smul]
  have hdet_mul : realEmb τ₀ (D.nrd (γ * δ).1.val) =
      realEmb τ₀ (D.nrd γ.1.val) * realEmb τ₀ (D.nrd δ.1.val) := by
    simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
  have hprod_other : ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, realEmb τ.1 (D.nrd δ.1.val) =
      (realEmb τ₀ (D.nrd δ.1.val))⁻¹ := by
    have h1 := indefCosetStab_nrd_prod_eq_one D τ₀ hcurve K hcpt (⟨u, hu, hconj⟩ : δ ∈ D.indefCosetStab τ₀ K q'')
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ₀)] at h1
    have hsub : ∏ τ ∈ Finset.univ.erase τ₀, realEmb τ (D.nrd δ.1.val) =
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, realEmb τ.1 (D.nrd δ.1.val) :=
      Finset.prod_subtype (Finset.univ.erase τ₀) (p := fun τ ↦ τ ≠ τ₀)
        (fun _ ↦ by simp) fun τ ↦ realEmb τ (D.nrd δ.1.val)
    rw [hsub] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hscale_δ : indefWeightScale D τ₀ w δ.1 = (realEmb τ₀ (D.nrd δ.1.val)) ^ (2 - k₀) := by
    have hpos_τ (τ : {τ : InfinitePlace F // τ ≠ τ₀}) : 0 < realEmb τ.1 (D.nrd δ.1.val) :=
      nrd_pos_of_ramInfPlace D τ.1 (hcurve.2 τ.1 τ.2) δ.1.ne_zero
    have hprod_zpow : ∀ s : Finset {τ : InfinitePlace F // τ ≠ τ₀},
        (∏ τ ∈ s, |realEmb τ.1 (D.nrd δ.1.val)| ^ ((2 : ℤ) * w.detPow τ.1 + ((w.k τ.1 : ℤ) - 2))) =
        (∏ τ ∈ s, realEmb τ.1 (D.nrd δ.1.val)) ^ (k₀ - 2) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert τ t hτ ih =>
        have hpow : (2 : ℤ) * w.detPow τ.1 + ((w.k τ.1 : ℤ) - 2) = k₀ - 2 := by linarith [hconst τ.1]
        rw [Finset.prod_insert hτ, Finset.prod_insert hτ, abs_of_pos (hpos_τ τ), hpow, ih, mul_zpow]
    simp only [indefWeightScale]
    rw [hprod_zpow Finset.univ, hprod_other, inv_zpow, ← zpow_neg]
    congr 1; ring
  have hrep : D.indefWeightRep τ₀ w δ.1 (D.indefWeightRep τ₀ w (γ * δ).1⁻¹ (indefWeightBasis D τ₀ w α)) =
      D.indefWeightRep τ₀ w γ.1⁻¹ (indefWeightBasis D τ₀ w α) := by
    rw [Subgroup.coe_mul, mul_inv_rev]
    change (D.indefWeightRep τ₀ w δ.1 * D.indefWeightRep τ₀ w (δ.1⁻¹ * γ.1⁻¹))
        (indefWeightBasis D τ₀ w α) = _
    rw [← map_mul]; simp
  have hdet_C_ne : (realEmb τ₀ (D.nrd δ.1.val) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt δ.2)
  have hpow_δ : (realEmb τ₀ (D.nrd δ.1.val) : ℂ) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1) *
      (realEmb τ₀ (D.nrd δ.1.val) : ℂ) ^ (2 - k₀) =
      (realEmb τ₀ (D.nrd δ.1.val) : ℂ) ^ (1 - w.detPow τ₀) := by
    rw [← zpow_add₀ hdet_C_ne]
    congr 1; linarith [hconst τ₀]
  dsimp only [indefSlash, poincareRawTerm]
  rw [map_smul, hrep, smul_smul, hφ_eq, hdet_mul, hden, hsmul, Subgroup.coe_mul,
    indefWeightScale_mul, hscale_δ]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_zpow, mul_zpow, zpow_neg, zpow_natCast, map_mul,
    map_inv₀, map_pow, map_zpow₀, Complex.conj_ofReal, Complex.conj_conj]
  calc (((realEmb τ₀ (D.nrd δ.1.val) : ℂ) ^ (1 - w.detPow τ₀) *
          (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit δ.1) y ^ w.k τ₀)⁻¹) *
        (((finIdeleNorm (D.adelicNrd q'') : ℝ) : ℂ) ^ (2 - k₀) *
          (conj (φ (q'⁻¹ * D.diagEmb γ.1 * q'')) *
            conj (((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ) *
            (realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1) *
            (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.1)
              (((D.toGL2Real τ₀ hsplit δ.1) • y : UpperHalfPlane) : ℂ) ^ w.k τ₀)⁻¹ *
            conj (bergmanFactor1D (w.k τ₀) z
              ((D.toGL2Real τ₀ hsplit γ.1) • ((D.toGL2Real τ₀ hsplit δ.1) • y))) *
            (indefWeightScale D τ₀ w γ.1 : ℂ))))
      = ((finIdeleNorm (D.adelicNrd q'') : ℝ) : ℂ) ^ (2 - k₀) *
          (conj (φ (q'⁻¹ * D.diagEmb γ.1 * q'')) *
            conj (((w.k τ₀ : ℝ) - 1) / (4 * Real.pi) : ℂ) *
            ((realEmb τ₀ (D.nrd γ.1.val) : ℂ) ^ ((w.k τ₀ : ℤ) + w.detPow τ₀ - 1) *
              (realEmb τ₀ (D.nrd δ.1.val) : ℂ) ^ (1 - w.detPow τ₀)) *
            ((UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ.1)
              (((D.toGL2Real τ₀ hsplit δ.1) • y : UpperHalfPlane) : ℂ) ^ w.k τ₀)⁻¹ *
              (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit δ.1) y ^ w.k τ₀)⁻¹) *
            conj (bergmanFactor1D (w.k τ₀) z
              ((D.toGL2Real τ₀ hsplit γ.1) • ((D.toGL2Real τ₀ hsplit δ.1) • y))) *
            (indefWeightScale D τ₀ w γ.1 : ℂ)) := by ring
    _ = _ := by
        rw [← hpow_δ]
        ring

end Lib.HilbertGalois
