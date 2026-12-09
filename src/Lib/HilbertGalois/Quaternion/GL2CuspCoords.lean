module

public import Lib.HilbertGalois.Quaternion.GL2CuspLattice
public import Lib.HilbertGalois.Quaternion.GL2OrbitUnfold
import Lib.HilbertGalois.Quaternion.UhpUTCoords
import Mathlib.Tactic.TypeStar

/-!
# Cusp coordinates, subgroup orbit unfolding, and hyperplane change of variables

Round-8 helper ticket 1/3 for Shimizu (1963) Lemma 5 (`GL2CuspHoroballInt`):
* `hilbertXT`: `(x, t) ↦ (x_τ + i e^{t_τ})_τ` parameterization of `ℍ^F`.
* `hyperplaneParam`: `(w, s) ↦ (w / g + extZeroSum τ₀ s τ)_τ` measure-preserving parameterization
  of `ℝ^F` separating `∑ t_τ = w` from the zero-sum hyperplane `s`.
* `lintegral_quotMeasureSubgroup_tsum_le`: unfolds a subgroup `S₀ ≤ S` against a countable sum
  over `Y`, bounding `∫⁻ ∑' y, f y ∂μ_S ≤ ∑' o : Quotient S₀ Y, ∫⁻ f o.out ∂volume`.
* `lintegral_hilbertHalfSpace_xt`: `∫⁻ z, f z ∂volume = ∫⁻ (x, t), e^{-∑ t_τ} f(hilbertXT x t)`.
* `lintegral_hyperplaneParam`: `∫⁻ t, f t ∂volume = ∫⁻ w, ∫⁻ s, f(hyperplaneParam τ₀ (w, s))`.
* `lintegral_exp_neg_Ioi_lt_top`: `∫⁻ w in Set.Ioi a, ENNReal.ofReal (Real.exp (-α * w)) < ⊤`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Parameterization `(x, t) ↦ (x_τ + i e^{t_τ})_τ` of `HilbertHalfSpace F`. -/
def hilbertXT (x t : InfinitePlace F → ℝ) : HilbertHalfSpace F :=
  fun τ ↦ UpperHalfPlane.mk ⟨x τ, Real.exp (t τ)⟩ (Real.exp_pos (t τ))

/-- Measure-preserving linear parameterization separating `w = ∑ t_τ` from the zero-sum
hyperplane `s : {τ // τ ≠ τ₀} → ℝ`. -/
def hyperplaneParam (τ₀ : InfinitePlace F)
    (p : ℝ × ({τ : InfinitePlace F // τ ≠ τ₀} → ℝ)) : InfinitePlace F → ℝ :=
  fun τ ↦ p.1 / (Fintype.card (InfinitePlace F) : ℝ) + extZeroSum τ₀ p.2 τ

/-- Unfolding bound for a subgroup `S₀ ≤ S ≤ projGamma P 𝔫 c` acting on a countable index set `Y`:
passing from `quotMeasureSubgroup P 𝔫 c S` to `S₀` and unfolding `S₀`-orbits bounds the quotient
integral by the sum of full-space `volume` integrals over `S₀`-orbit representatives. -/
theorem lintegral_quotMeasureSubgroup_tsum_le (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) {S₀ S : Subgroup (projGamma P 𝔫 c)} (hS₀ : S₀ ≤ S)
    {Y : Type*} [Countable Y] [MulAction S₀ Y]
    {f : Y → HilbertHalfSpace F → ℝ≥0∞} (hf : ∀ y, Measurable (f y))
    (hf_inv : ∀ (s : S₀) (y : Y) (z : HilbertHalfSpace F), f (s • y) (s • z) = f y z)
    (hsum_inv : ∀ (s : S) (z : HilbertHalfSpace F), (∑' y : Y, f y (s • z)) = ∑' y : Y, f y z) :
    ∫⁻ z, (∑' y : Y, f y z) ∂(quotMeasureSubgroup P 𝔫 c S) ≤
      ∑' o : MulAction.orbitRel.Quotient S₀ Y, ∫⁻ z, f o.out z ∂volume := by
  let _ := hsum_inv
  have : Countable (PGammaAt (K1 𝔫) (componentRep P c)) :=
    countable_PGammaAt (K1 𝔫) (componentRep P c)
  have : Countable S :=
    Function.Injective.countable ((projGammaEquivPGammaAt P 𝔫 c).injective.comp Subtype.coe_injective)
  have : Countable S₀ :=
    Function.Injective.countable ((projGammaEquivPGammaAt P 𝔫 c).injective.comp Subtype.coe_injective)
  have : Countable (MulAction.orbitRel.Quotient S₀ Y) := Quotient.countable
  let _ : MeasurableSpace S := ⊤
  have : HasOrbitCutoff (Measure.count : Measure S) (HilbertHalfSpace F) :=
    hasOrbitCutoff_quotMeasureSubgroup P 𝔫 c S
  let β : HilbertHalfSpace F → ℝ≥0∞ := (Measure.count : Measure S).orbitCutoff
  have hβ : IsOrbitCutoff (Measure.count : Measure S) β :=
    Measure.isOrbitCutoff_orbitCutoff (Measure.count : Measure S)
  have hβ_sum : ∀ x, ∑' s : S, β (s • x) = 1 := (isOrbitCutoff_count_iff.1 hβ).2
  have hmeas_sum : Measurable (fun z ↦ ∑' y : Y, f y z) := Measurable.tsum hf
  rw [quotMeasureSubgroup, Measure.cutoffMeasure_def,
    lintegral_withDensity_eq_lintegral_mul volume hβ.measurable hmeas_sum]
  let e : (Σ o : MulAction.orbitRel.Quotient S₀ Y, MulAction.orbit S₀ o.out) ≃ Y :=
    (Equiv.sigmaCongrRight fun o ↦ Equiv.subtypeEquivRight fun y ↦ by
      have : (y ∈ MulAction.orbit S₀ o.out) ↔ (MulAction.orbitRel S₀ Y) y o.out := Iff.rfl
      rw [this]; conv_rhs => rw [← Quotient.out_eq o]
      exact (Quotient.eq (r := MulAction.orbitRel S₀ Y)).symm).trans
      (Equiv.sigmaFiberEquiv (Quotient.mk (MulAction.orbitRel S₀ Y)))
  have hsplit (z : HilbertHalfSpace F) :
      ∑' y : Y, f y z ≤ ∑' o : MulAction.orbitRel.Quotient S₀ Y, ∑' s₀ : S₀, f (s₀ • o.out) z := by
    rw [← e.tsum_eq (fun y ↦ f y z), tsum_sigma']
    refine tsum_le_tsum fun o ↦ ?_
    let ιo (w : MulAction.orbit S₀ o.out) : S₀ := Classical.choose w.2
    have hιo_spec (w : MulAction.orbit S₀ o.out) : ιo w • o.out = w.1 := Classical.choose_spec w.2
    have hιo_inj : Function.Injective ιo := fun w₁ w₂ h ↦ Subtype.ext <| by
      rw [← hιo_spec w₁, ← hιo_spec w₂, h]
    calc ∑' w : MulAction.orbit S₀ o.out, f (e ⟨o, w⟩) z
        = ∑' w : MulAction.orbit S₀ o.out, f (ιo w • o.out) z :=
          tsum_congr fun w ↦ by change f w.1 z = _; rw [hιo_spec w]
      _ ≤ ∑' s₀ : S₀, f (s₀ • o.out) z :=
          tsum_comp_le_tsum_of_injective hιo_inj (fun s₀ ↦ f (s₀ • o.out) z)
  have hmp_s₀ (s₀ : S₀) :
      MeasurePreserving (fun z : HilbertHalfSpace F ↦ s₀ • z) volume volume := by
    have hact : (fun z : HilbertHalfSpace F ↦ s₀ • z) =
        fun z ↦ (projGammaEquivPGammaAt P 𝔫 c s₀.1).1 • z :=
      funext fun z ↦ (projGammaEquivPGammaAt_smul P 𝔫 c s₀.1 z).symm
    rw [hact]
    exact measurePreserving_smul_PGL2 (projGammaEquivPGammaAt P 𝔫 c s₀.1).1
  calc ∫⁻ z, β z * ∑' y : Y, f y z ∂volume
      ≤ ∫⁻ z, β z * ∑' o : MulAction.orbitRel.Quotient S₀ Y, ∑' s₀ : S₀, f (s₀ • o.out) z ∂volume :=
        lintegral_mono fun z ↦ mul_le_mul_of_nonneg_left (hsplit z) zero_le
    _ = ∫⁻ z, ∑' o : MulAction.orbitRel.Quotient S₀ Y, ∑' s₀ : S₀, β z * f (s₀ • o.out) z ∂volume :=
        lintegral_congr fun z ↦ by simp_rw [ENNReal.tsum_mul_left]
    _ = ∑' o : MulAction.orbitRel.Quotient S₀ Y, ∑' s₀ : S₀, ∫⁻ z, β z * f (s₀ • o.out) z ∂volume := by
        refine (lintegral_tsum (f := fun (o : MulAction.orbitRel.Quotient S₀ Y) z ↦
            ∑' s₀ : S₀, β z * f (s₀ • o.out) z)
          fun o ↦ (Measurable.tsum fun s₀ ↦ hβ.measurable.mul (hf _)).aemeasurable).trans ?_
        exact tsum_congr fun o ↦
          lintegral_tsum (f := fun s₀ z ↦ β z * f (s₀ • o.out) z)
            fun s₀ ↦ (hβ.measurable.mul (hf _)).aemeasurable
    _ = ∑' o : MulAction.orbitRel.Quotient S₀ Y, ∑' s₀ : S₀, ∫⁻ x, β (s₀ • x) * f o.out x ∂volume := by
        refine tsum_congr fun o ↦ tsum_congr fun s₀ ↦ ?_
        have hcomp := (hmp_s₀ s₀).lintegral_comp (hβ.measurable.mul (hf (s₀ • o.out)))
        refine hcomp.symm.trans (lintegral_congr fun x ↦ ?_)
        dsimp only [Function.comp_def, Pi.mul_apply]; rw [hf_inv s₀ o.out x]
    _ = ∑' o : MulAction.orbitRel.Quotient S₀ Y, ∫⁻ x, (∑' s₀ : S₀, β (s₀ • x)) * f o.out x ∂volume := by
        refine tsum_congr fun o ↦ ?_
        refine (lintegral_tsum (f := fun s₀ x ↦ β (s₀ • x) * f o.out x)
          fun s₀ ↦ ((hβ.measurable.comp (hmp_s₀ s₀).measurable).mul (hf o.out)).aemeasurable).symm.trans ?_
        exact lintegral_congr fun x ↦ by rw [ENNReal.tsum_mul_right]
    _ ≤ ∑' o : MulAction.orbitRel.Quotient S₀ Y, ∫⁻ x, f o.out x ∂volume := by
        refine tsum_le_tsum fun o ↦ lintegral_mono fun x ↦ ?_
        have hinj : Function.Injective (fun s₀ : S₀ ↦ (⟨s₀.1, hS₀ s₀.2⟩ : S)) :=
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
        have hle : ∑' s₀ : S₀, β (s₀ • x) ≤ 1 := by
          calc ∑' s₀ : S₀, β (s₀ • x)
              ≤ ∑' s : S, β (s • x) := tsum_comp_le_tsum_of_injective hinj (fun s : S ↦ β (s • x))
            _ = 1 := hβ_sum x
        exact (mul_le_mul_of_nonneg_right hle zero_le).trans_eq (one_mul _)

/-- Hyperbolic volume integral on `HilbertHalfSpace F` in `(x, t) = (Re z, log Im z)` coordinates
has density `exp (-∑ τ, t τ)` against Lebesgue measure `volume.prod volume`. -/
theorem lintegral_hilbertHalfSpace_xt {f : HilbertHalfSpace F → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : HilbertHalfSpace F, f z ∂volume =
      ∫⁻ p : (InfinitePlace F → ℝ) × (InfinitePlace F → ℝ),
        ENNReal.ofReal (Real.exp (-∑ τ : InfinitePlace F, p.2 τ)) *
          f (hilbertXT p.1 p.2) ∂(volume.prod volume) := by
  let _ := ‹NumberField.IsTotallyReal F›
  let e₁ : (InfinitePlace F → ℝ × ℝ) ≃ᵐ HilbertHalfSpace F :=
    MeasurableEquiv.piCongrRight fun _ ↦ uhpUTEquiv
  let e₂ : (InfinitePlace F → ℝ × ℝ) ≃ᵐ (InfinitePlace F → ℝ) × (InfinitePlace F → ℝ) :=
    MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (InfinitePlace F)
  have hmp₁ : MeasurePreserving e₁ volume volume :=
    volume_preserving_pi (fun _ : InfinitePlace F ↦ measurePreserving_uhpUTEquiv)
  have hmp₂ : MeasurePreserving e₂ volume volume :=
    volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (InfinitePlace F)
  have hmp_comp : MeasurePreserving (e₁ ∘ e₂.symm) (volume.prod volume) volume := by
    simpa only [Measure.volume_eq_prod] using hmp₁.comp hmp₂.symm
  have heq : ∀ u t : InfinitePlace F → ℝ,
      e₁ (e₂.symm (u, t)) = hilbertXT (fun τ ↦ u τ * Real.exp (t τ)) t := fun u t ↦ by
    ext τ; rfl
  have hmeas_xt : Measurable (fun p : (InfinitePlace F → ℝ) × (InfinitePlace F → ℝ) ↦
      hilbertXT p.1 p.2) := by
    have hfun : (fun p : (InfinitePlace F → ℝ) × (InfinitePlace F → ℝ) ↦ hilbertXT p.1 p.2) =
        fun p ↦ e₁ (e₂.symm (fun τ ↦ p.1 τ * Real.exp (-p.2 τ), p.2)) := by
      ext ⟨x, t⟩ τ
      rw [heq (fun τ ↦ x τ * Real.exp (-t τ)) t]
      apply Complex.ext <;> dsimp [hilbertXT]
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hfun]
    refine (e₁.measurable.comp e₂.symm.measurable).comp (Measurable.prodMk ?_ measurable_snd)
    exact measurable_pi_iff.mpr fun τ ↦
      ((measurable_pi_apply τ).comp measurable_fst).mul
        (Real.measurable_exp.comp ((measurable_pi_apply τ).comp measurable_snd).neg)
  have hscale (t : InfinitePlace F → ℝ) (g : (InfinitePlace F → ℝ) → ℝ≥0∞) (hg : Measurable g) :
      ∫⁻ u : InfinitePlace F → ℝ, g (fun τ ↦ u τ * Real.exp (t τ)) ∂volume =
        ENNReal.ofReal (Real.exp (-∑ τ : InfinitePlace F, t τ)) * ∫⁻ x : InfinitePlace F → ℝ, g x ∂volume := by
    let Φ : (InfinitePlace F → ℝ) → (InfinitePlace F → ℝ) := fun u τ ↦ u τ * Real.exp (t τ)
    have hΦ_meas : Measurable Φ :=
      measurable_pi_iff.mpr fun τ ↦ (measurable_pi_apply τ).mul measurable_const
    have hmap_coord (τ : InfinitePlace F) :
        Measure.map (fun u : ℝ ↦ u * Real.exp (t τ)) volume =
          ENNReal.ofReal (Real.exp (-t τ)) • (volume : Measure ℝ) := by
      ext s hs
      rw [Measure.map_apply (measurable_mul_const _) hs, _root_.smul_apply, smul_eq_mul,
        Real.volume_preimage_mul_right (Real.exp_pos (t τ)).ne',
        abs_inv, abs_of_pos (Real.exp_pos (t τ)), Real.exp_neg]
    have hmap_pi : Measure.map Φ (volume : Measure (InfinitePlace F → ℝ)) =
        ENNReal.ofReal (Real.exp (-∑ τ : InfinitePlace F, t τ)) • volume := by
      change Measure.map Φ (Measure.pi fun _ ↦ volume) = _
      have hsf (τ : InfinitePlace F) :
          SigmaFinite ((volume : Measure ℝ).map (fun u : ℝ ↦ u * Real.exp (t τ))) :=
        (Homeomorph.mulRight₀ (Real.exp (t τ)) (Real.exp_pos _).ne').toMeasurableEquiv.sigmaFinite_map
      rw [Measure.pi_map_pi (fun τ ↦ (measurable_mul_const _).aemeasurable)]
      refine Measure.pi_eq fun s _ ↦ ?_
      rw [_root_.smul_apply, smul_eq_mul, MeasureTheory.volume_pi, Measure.pi_pi]
      simp_rw [hmap_coord, _root_.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
        ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum,
        ← Finset.sum_neg_distrib]
    rw [← lintegral_map hg hΦ_meas, hmap_pi, lintegral_smul_measure, smul_eq_mul]
  have hmeas_inner : Measurable fun p : (InfinitePlace F → ℝ) × (InfinitePlace F → ℝ) ↦
      f (hilbertXT (fun τ ↦ p.1 τ * Real.exp (p.2 τ)) p.2) := by
    have : (fun p : (InfinitePlace F → ℝ) × (InfinitePlace F → ℝ) ↦
        f (hilbertXT (fun τ ↦ p.1 τ * Real.exp (p.2 τ)) p.2)) = f ∘ (e₁ ∘ e₂.symm) :=
      funext fun ⟨u, t⟩ ↦ congrArg f (heq u t).symm
    rw [this]; exact hf.comp hmp_comp.measurable
  have hmeas_rhs : Measurable fun p : (InfinitePlace F → ℝ) × (InfinitePlace F → ℝ) ↦
      ENNReal.ofReal (Real.exp (-∑ τ : InfinitePlace F, p.2 τ)) * f (hilbertXT p.1 p.2) := by
    refine (Measurable.ennreal_ofReal (Real.measurable_exp.comp ?_)).mul (hf.comp hmeas_xt)
    exact (Finset.measurable_sum Finset.univ fun τ _ ↦ (measurable_pi_apply τ).comp measurable_snd).neg
  have heq' : ∀ p : (InfinitePlace F → ℝ) × (InfinitePlace F → ℝ),
      e₁ (e₂.symm p) = hilbertXT (fun τ ↦ p.1 τ * Real.exp (p.2 τ)) p.2 := fun p ↦ heq p.1 p.2
  rw [← hmp_comp.lintegral_comp hf]
  simp_rw [Function.comp_apply, heq']
  rw [lintegral_prod_symm _ hmeas_inner.aemeasurable]
  calc ∫⁻ t : InfinitePlace F → ℝ, ∫⁻ u : InfinitePlace F → ℝ,
        f (hilbertXT (fun τ ↦ u τ * Real.exp (t τ)) t) ∂volume ∂volume
      = ∫⁻ t : InfinitePlace F → ℝ,
          ENNReal.ofReal (Real.exp (-∑ τ : InfinitePlace F, t τ)) *
            ∫⁻ x : InfinitePlace F → ℝ, f (hilbertXT x t) ∂volume ∂volume := by
        refine lintegral_congr fun t ↦ hscale t (fun x ↦ f (hilbertXT x t)) ?_
        exact hf.comp (hmeas_xt.comp (measurable_id.prodMk measurable_const))
    _ = ∫⁻ t : InfinitePlace F → ℝ, ∫⁻ x : InfinitePlace F → ℝ,
          ENNReal.ofReal (Real.exp (-∑ τ : InfinitePlace F, t τ)) * f (hilbertXT x t) ∂volume ∂volume := by
        refine lintegral_congr fun t ↦ (lintegral_const_mul _ ?_).symm
        exact hf.comp (hmeas_xt.comp (measurable_id.prodMk measurable_const))
    _ = ∫⁻ p : (InfinitePlace F → ℝ) × (InfinitePlace F → ℝ),
          ENNReal.ofReal (Real.exp (-∑ τ : InfinitePlace F, p.2 τ)) *
            f (hilbertXT p.1 p.2) ∂(volume.prod volume) :=
        (lintegral_prod_symm _ hmeas_rhs.aemeasurable).symm

/-- `hyperplaneParam τ₀` has Jacobian determinant `1`, splitting `∫⁻ t : InfinitePlace F → ℝ` into
`∫⁻ w : ℝ, ∫⁻ s : {τ // τ ≠ τ₀} → ℝ`. -/
theorem lintegral_hyperplaneParam (τ₀ : InfinitePlace F)
    {f : (InfinitePlace F → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t : InfinitePlace F → ℝ, f t ∂volume =
      ∫⁻ w : ℝ, ∫⁻ s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ,
        f (hyperplaneParam τ₀ (w, s)) ∂volume ∂volume := by
  let _ := ‹NumberField.IsTotallyReal F›
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hg_pos : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let e_sub := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace F ↦ ℝ) (fun τ ↦ τ = τ₀)
  let e_uniq : ({τ : InfinitePlace F // τ = τ₀} → ℝ) ≃ᵐ ℝ :=
    MeasurableEquiv.funUnique {τ : InfinitePlace F // τ = τ₀} ℝ
  let e : (InfinitePlace F → ℝ) ≃ᵐ ℝ × ({τ : InfinitePlace F // τ ≠ τ₀} → ℝ) :=
    e_sub.trans (e_uniq.prodCongr (MeasurableEquiv.refl _))
  have hmp_sub := volume_preserving_piEquivPiSubtypeProd (fun _ : InfinitePlace F ↦ ℝ) (fun τ ↦ τ = τ₀)
  have hmp_uniq := volume_preserving_funUnique {τ : InfinitePlace F // τ = τ₀} ℝ
  have hmp_e : MeasurePreserving e volume (volume.prod volume) := by
    have hmp_sub' : MeasurePreserving e_sub volume (volume.prod volume) := by
      have hfin : Subtype.fintype (fun τ ↦ τ = τ₀) = Fintype.subtypeEq τ₀ := Subsingleton.elim _ _
      rw [Measure.volume_eq_prod] at hmp_sub
      convert hmp_sub using 2
      rw [hfin]
    convert (hmp_uniq.prod (MeasurePreserving.id volume)).comp hmp_sub'
    funext p; rfl
  let J (w : ℝ) (s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ) : InfinitePlace F → ℝ :=
    e.symm (w, s)
  have hJ_meas : Measurable (fun p : ℝ × ({τ : InfinitePlace F // τ ≠ τ₀} → ℝ) ↦ J p.1 p.2) :=
    e.symm.measurable
  have hcard : (Fintype.card {τ : InfinitePlace F // τ ≠ τ₀} : ℝ) = g - 1 := by
    rw [Fintype.card_subtype_compl, show Fintype.card {x : InfinitePlace F // x = τ₀} = 1 from
      Fintype.card_unique, Nat.cast_sub Fintype.card_pos]
    simp [g]
  have he_symm (a : ℝ) (b : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ) :
      e.symm (a, b) = fun τ ↦ if h : τ = τ₀ then a else b ⟨τ, h⟩ := by
    apply (e.symm_apply_eq).mpr
    symm
    apply Prod.ext
    · change e_uniq (fun τ' ↦ if h : τ'.1 = τ₀ then a else b ⟨τ'.1, h⟩) = a
      simp [e_uniq]
    · ext σ
      change (if h : σ.1 = τ₀ then a else b ⟨σ.1, h⟩) = b σ
      simp [σ.2]
  have hJ_eq (w : ℝ) (s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ) :
      J (w - ∑ σ, (w / g + s σ)) (fun σ ↦ w / g + s σ) = hyperplaneParam τ₀ (w, s) := by
    ext τ
    change e.symm (w - ∑ σ, (w / g + s σ), fun σ ↦ w / g + s σ) τ = w / g + extZeroSum τ₀ s τ
    rw [he_symm]
    by_cases hτ : τ = τ₀
    · simp only [hτ, ↓reduceDIte, extZeroSum]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      field_simp [hg_pos]; ring
    · simp only [hτ, ↓reduceDIte, extZeroSum]
  have hmeas_shift : Measurable fun p : ℝ × ({τ : InfinitePlace F // τ ≠ τ₀} → ℝ) ↦
      f (J (p.1 - ∑ σ, p.2 σ) p.2) := by
    refine hf.comp (hJ_meas.comp (Measurable.prodMk ?_ measurable_snd))
    exact measurable_fst.sub (Finset.measurable_sum Finset.univ fun σ _ ↦
      (measurable_pi_apply σ).comp measurable_snd)
  rw [← hmp_e.symm.lintegral_comp hf]
  change ∫⁻ p : ℝ × ({τ : InfinitePlace F // τ ≠ τ₀} → ℝ), f (J p.1 p.2) ∂(volume.prod volume) = _
  rw [lintegral_prod_symm (fun p ↦ f (J p.1 p.2)) (hf.comp hJ_meas).aemeasurable]
  calc ∫⁻ s' : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ, ∫⁻ w : ℝ, f (J w s') ∂volume ∂volume
      = ∫⁻ s' : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ,
          ∫⁻ w : ℝ, f (J (w - ∑ σ, s' σ) s') ∂volume ∂volume := by
        refine lintegral_congr fun s' ↦ ?_
        exact ((measurePreserving_sub_right (volume : Measure ℝ) (∑ σ, s' σ)).lintegral_comp
          (hf.comp (hJ_meas.comp (measurable_id.prodMk measurable_const)))).symm
    _ = ∫⁻ p : ℝ × ({τ : InfinitePlace F // τ ≠ τ₀} → ℝ),
          f (J (p.1 - ∑ σ, p.2 σ) p.2) ∂(volume.prod volume) :=
        (lintegral_prod_symm _ hmeas_shift.aemeasurable).symm
    _ = ∫⁻ w : ℝ, ∫⁻ s' : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ,
          f (J (w - ∑ σ, s' σ) s') ∂volume ∂volume :=
        lintegral_prod _ hmeas_shift.aemeasurable
    _ = ∫⁻ w : ℝ, ∫⁻ s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ,
          f (J (w - ∑ σ, (w / g + s σ)) (fun σ ↦ w / g + s σ)) ∂volume ∂volume := by
        refine lintegral_congr fun w ↦ ?_
        exact ((measurePreserving_add_left (volume : Measure ({τ : InfinitePlace F // τ ≠ τ₀} → ℝ))
          (fun _ ↦ w / g)).lintegral_comp
          (hf.comp (hJ_meas.comp ((measurable_const.sub (Finset.measurable_sum Finset.univ
            fun σ _ ↦ measurable_pi_apply σ)).prodMk measurable_id)))).symm
    _ = ∫⁻ w : ℝ, ∫⁻ s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ,
          f (hyperplaneParam τ₀ (w, s)) ∂volume ∂volume := by
        refine lintegral_congr fun w ↦ lintegral_congr fun s ↦ ?_
        rw [hJ_eq w s]

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] in
/-- Exponential tail finiteness `∫⁻ w in Set.Ioi a, ENNReal.ofReal (Real.exp (-α * w)) < ⊤` for
any `α > 0` and `a : ℝ`. -/
theorem lintegral_exp_neg_Ioi_lt_top {α : ℝ} (hα : 0 < α) (a : ℝ) :
    ∫⁻ w in Set.Ioi a, ENNReal.ofReal (Real.exp (-α * w)) ∂volume < ⊤ := by
  have hcov : Set.Ioi a ⊆ ⋃ n : ℕ, Set.Ico (a + n) (a + n + 1) := fun w hw ↦ by
    refine Set.mem_iUnion.mpr ⟨⌊w - a⌋₊, ?_, ?_⟩
    · linarith [Nat.floor_le (sub_nonneg.mpr (le_of_lt hw))]
    · linarith [Nat.lt_floor_add_one (w - a)]
  have hterm (n : ℕ) :
      ∫⁻ w in Set.Ico (a + n) (a + n + 1), ENNReal.ofReal (Real.exp (-α * w)) ∂volume ≤
        ENNReal.ofReal (Real.exp (-α * a)) * (ENNReal.ofReal (Real.exp (-α))) ^ n := by
    calc ∫⁻ w in Set.Ico (a + n) (a + n + 1), ENNReal.ofReal (Real.exp (-α * w)) ∂volume
        ≤ ∫⁻ _ in Set.Ico (a + n) (a + n + 1),
            ENNReal.ofReal (Real.exp (-α * (a + n))) ∂volume := by
          refine setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun w hw ↦ ?_)
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hw.1]))
      _ = ENNReal.ofReal (Real.exp (-α * (a + n))) * volume (Set.Ico (a + (n : ℝ)) (a + n + 1)) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (Real.exp (-α * a)) * (ENNReal.ofReal (Real.exp (-α))) ^ n := by
          rw [Real.volume_Ico, show a + (n : ℝ) + 1 - (a + n) = 1 by ring, ENNReal.ofReal_one, mul_one,
            mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
            show -α * (n : ℝ) = (n : ℝ) * (-α) by ring, Real.exp_natCast_mul,
            ENNReal.ofReal_pow (Real.exp_pos _).le]
  calc ∫⁻ w in Set.Ioi a, ENNReal.ofReal (Real.exp (-α * w)) ∂volume
      ≤ ∫⁻ w in ⋃ n : ℕ, Set.Ico (a + n) (a + n + 1),
          ENNReal.ofReal (Real.exp (-α * w)) ∂volume := lintegral_mono_set hcov
    _ ≤ ∑' n : ℕ, ∫⁻ w in Set.Ico (a + n) (a + n + 1),
          ENNReal.ofReal (Real.exp (-α * w)) ∂volume := lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-α * a)) * (ENNReal.ofReal (Real.exp (-α))) ^ n :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (Real.exp (-α * a)) * ∑' n : ℕ, (ENNReal.ofReal (Real.exp (-α))) ^ n :=
        ENNReal.tsum_mul_left
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (by rw [tsum_geometric_lt_top, ENNReal.ofReal_lt_one]; exact Real.exp_lt_one_iff.mpr (by linarith))

end Lib.HilbertGalois
