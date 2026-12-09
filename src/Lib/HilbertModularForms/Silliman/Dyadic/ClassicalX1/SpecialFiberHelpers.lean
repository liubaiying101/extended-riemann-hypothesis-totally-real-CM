module

public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.Normalization.ProjectiveLine
import Mathlib.Tactic.Lemma

/-!
# Special-Fiber Open Immersions and Generic Chart Helpers

Auxiliary ring-equivalence, special-fiber open-immersion, and generic `infinityChart`
non-unit lemmas extracted from `OrdinaryAffineModel` to keep modules small and fast.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits IsLocalRing TauCeti TauCeti.AlgebraicGeometry
open projectiveLineNormalization
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section SpecialFiberHelpers

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- Canonical residue-field identification `(O ⧸ Ideal.span {ϖ}) ≃+* ResidueField O`. -/
def quotSpanUniformizerEquivResidueField {ϖ : O} (hϖ : Irreducible ϖ) :
    (O ⧸ Ideal.span {ϖ}) ≃+* ResidueField O :=
  have hmax : Ideal.span {ϖ} = maximalIdeal O :=
    eq_maximalIdeal (PrincipalIdealRing.isMaximal_of_irreducible hϖ)
  (Ideal.quotEquivOfEq (by rw [hmax, ← ker_residue])).trans
    (RingHom.quotientKerEquivOfSurjective (residue_surjective (R := O)))

lemma quotSpanUniformizerEquivResidueField_mk {ϖ : O} (hϖ : Irreducible ϖ) (r : O) :
    quotSpanUniformizerEquivResidueField O hϖ (Ideal.Quotient.mk _ r) =
      algebraMap O (ResidueField O) r := by
  simp [quotSpanUniformizerEquivResidueField, ResidueField.algebraMap_eq]

/-- For any `O`-algebra `R`, identifies `R ⧸ Ideal.span {algebraMap O R ϖ} ≃+* R ⊗[O] ResidueField O`. -/
def quotientSpanEquivTensorResidueField {ϖ : O} (hϖ : Irreducible ϖ)
    (R : Type) [CommRing R] [Algebra O R] :
    (R ⧸ Ideal.span {algebraMap O R ϖ}) ≃+* (R ⊗[O] ResidueField O) := by
  let k := ResidueField O
  let e_res := quotSpanUniformizerEquivResidueField O hϖ
  let I : Ideal R := Ideal.span {algebraMap O R ϖ}
  have hϖ0 : algebraMap O k ϖ = 0 := by
    rw [ResidueField.algebraMap_eq, residue_eq_zero_iff]
    exact (eq_maximalIdeal (PrincipalIdealRing.isMaximal_of_irreducible hϖ)) ▸ Ideal.subset_span rfl
  let toT : R ⧸ I →+* R ⊗[O] k :=
    Ideal.Quotient.lift I (Algebra.TensorProduct.includeLeftRingHom) fun r hr ↦ by
      rw [Ideal.mem_span_singleton] at hr
      obtain ⟨s, rfl⟩ := hr
      rw [Algebra.TensorProduct.includeLeftRingHom_apply, ← Algebra.smul_def,
        TensorProduct.smul_tmul, Algebra.smul_def, mul_one, hϖ0, TensorProduct.tmul_zero]
  let fromK₀ : k →+* R ⧸ I :=
    (Ideal.Quotient.lift (Ideal.span {ϖ}) ((Ideal.Quotient.mk I).comp (algebraMap O R)) fun r hr ↦ by
      rw [Ideal.mem_span_singleton] at hr
      obtain ⟨s, rfl⟩ := hr
      rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)).comp e_res.symm.toRingHom
  have hfromK₀ (r : O) : fromK₀ (algebraMap O k r) = algebraMap O (R ⧸ I) r := by
    dsimp only [fromK₀]
    rw [RingHom.comp_apply]
    have hmk : e_res.symm (algebraMap O k r) = Ideal.Quotient.mk (Ideal.span {ϖ}) r :=
      e_res.symm_apply_eq.mpr (quotSpanUniformizerEquivResidueField_mk O hϖ r).symm
    change Ideal.Quotient.lift (Ideal.span {ϖ}) ((Ideal.Quotient.mk I).comp (algebraMap O R)) _
        (e_res.symm (algebraMap O k r)) = _
    rw [hmk, Ideal.Quotient.lift_mk]; rfl
  let fromK : k →ₐ[O] R ⧸ I := { toRingHom := fromK₀, commutes' := hfromK₀ }
  let fromT : R ⊗[O] k →+* R ⧸ I :=
    (Algebra.TensorProduct.lift (Ideal.Quotient.mkₐ O I) fromK fun _ _ ↦ Commute.all _ _).toRingHom
  refine RingEquiv.ofRingHom toT fromT ?_ ?_
  · apply RingHom.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r y =>
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (e_res.symm y)
      have hys : y = algebraMap O k s := by
        have := congrArg e_res hs
        rw [e_res.apply_symm_apply, quotSpanUniformizerEquivResidueField_mk] at this
        exact this.symm
      rw [hys]
      change toT (fromT (r ⊗ₜ[O] algebraMap O k s)) = r ⊗ₜ[O] algebraMap O k s
      simp only [fromT, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul]
      change toT (Ideal.Quotient.mk I r * fromK₀ (algebraMap O k s)) = _
      rw [hfromK₀, toT.map_mul]
      have h1 : toT (Ideal.Quotient.mk I r) = r ⊗ₜ[O] (1 : k) := rfl
      have h2 : toT (algebraMap O (R ⧸ I) s) = (algebraMap O R s) ⊗ₜ[O] (1 : k) := rfl
      rw [h1, h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        mul_comm r, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    | add x y hx hy => simp only [RingHom.comp_apply, map_add, RingHom.id_apply] at hx hy ⊢; rw [hx, hy]
  · apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro r
    change fromT (toT (Ideal.Quotient.mk I r)) = Ideal.Quotient.mk I r
    simp [toT, fromT]

/-- Pullback of a chart `Spec (.of R) ⟶ X` along `Spec k ⟶ Spec O` to the special fiber. -/
def specialFiberOpenImmersionOfChart {ϖ : O} (hϖ : Irreducible ϖ)
    {R : Type} [CommRing R] [Algebra O R]
    {X : Scheme.{0}} [X.Over (Spec (.of O))]
    (ι : Spec (.of R) ⟶ X)
    (hι_over : ι ≫ (X ↘ Spec (.of O)) = Spec.map (CommRingCat.ofHom (algebraMap O R))) :
    Spec (.of (R ⧸ Ideal.span {algebraMap O R ϖ})) ⟶
      (specialFiber O (X ↘ Spec (.of O))).left :=
  let k := ResidueField O
  let e_ten := quotientSpanEquivTensorResidueField O hϖ R
  let e_spec : Spec (.of (R ⧸ Ideal.span {algebraMap O R ϖ})) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap O R)))
        (Spec.map (CommRingCat.ofHom (residue O))) :=
    Scheme.Spec.mapIso e_ten.symm.toCommRingCatIso.op ≪≫ (pullbackSpecIso O R k).symm
  let f_pb : pullback (Spec.map (CommRingCat.ofHom (algebraMap O R)))
      (Spec.map (CommRingCat.ofHom (residue O))) ⟶
      (specialFiber O (X ↘ Spec (.of O))).left :=
    pullback.lift (pullback.fst _ _ ≫ ι) (pullback.snd _ _)
      (by
        change pullback.fst _ _ ≫ ι ≫ (X ↘ Spec (.of O)) = _
        rw [hι_over, pullback.condition, ResidueField.algebraMap_eq])
  e_spec.hom ≫ f_pb

lemma isOpenImmersion_specialFiberOpenImmersionOfChart {ϖ : O} (hϖ : Irreducible ϖ)
    {R : Type} [CommRing R] [Algebra O R]
    {X : Scheme.{0}} [X.Over (Spec (.of O))]
    (ι : Spec (.of R) ⟶ X) [IsOpenImmersion ι]
    (hι_over : ι ≫ (X ↘ Spec (.of O)) = Spec.map (CommRingCat.ofHom (algebraMap O R))) :
    IsOpenImmersion (specialFiberOpenImmersionOfChart O hϖ ι hι_over) := by
  let k := ResidueField O
  let g := Spec.map (CommRingCat.ofHom (residue O))
  let fR := Spec.map (CommRingCat.ofHom (algebraMap O R))
  let fX := X ↘ Spec (.of O)
  let f_pb : pullback fR g ⟶ (specialFiber O fX).left :=
    pullback.lift (pullback.fst _ _ ≫ ι) (pullback.snd _ _)
      (by
        change pullback.fst _ _ ≫ ι ≫ fX = _
        rw [hι_over, pullback.condition, ResidueField.algebraMap_eq])
  have hpb_outer : IsPullback (pullback.snd fR g) (pullback.fst fR g) g (ι ≫ fX) := by
    rw [hι_over]; exact (IsPullback.of_hasPullback fR g).flip
  have hlift : f_pb ≫ (specialFiber O fX).hom = pullback.snd fR g := by
    change pullback.lift (pullback.fst fR g ≫ ι) (pullback.snd fR g) _ ≫ pullback.snd fX g = _
    exact pullback.lift_snd _ _ _
  have hpb_outer' : IsPullback (f_pb ≫ (specialFiber O fX).hom) (pullback.fst fR g) g (ι ≫ fX) :=
    hlift.symm ▸ hpb_outer
  have hpb_left : IsPullback f_pb (pullback.fst fR g) (specialFiberι O fX) ι :=
    IsPullback.of_right hpb_outer' (pullback.lift_fst _ _ _) (isPullback_specialFiber O fX).flip
  have : IsOpenImmersion f_pb := MorphismProperty.of_isPullback hpb_left.flip inferInstance
  dsimp only [specialFiberOpenImmersionOfChart]
  infer_instance

/-- Ring equivalence between quotients induced by a ring equivalence matching the ideals. -/
def quotEquivOfRingEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    {I : Ideal R} {J : Ideal S} (hIJ : Ideal.map e.toRingHom I = J) :
    (R ⧸ I) ≃+* (S ⧸ J) :=
  RingEquiv.ofRingHom
    (Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp e.toRingHom) fun _ hx ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ ▸ Ideal.mem_map_of_mem _ hx))
    (Ideal.Quotient.lift J ((Ideal.Quotient.mk I).comp e.symm.toRingHom) fun _ hy ↦ by
      rw [← hIJ, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hx)
    (by
      apply Ideal.Quotient.ringHom_ext; apply RingHom.ext; intro x; simp)
    (by
      apply Ideal.Quotient.ringHom_ext; apply RingHom.ext; intro y; simp)

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem isOpenImmersion_ιInfinity_gen {L : Type} [Field L] [Algebra O L] (u : Lˣ) :
    IsOpenImmersion (ιInfinity O u) := inferInstance

omit [IsDomain O] [IsDiscreteValuationRing O] in
theorem not_isUnit_ϖ_infGen {L : Type} [Field L] [Algebra O L] (u : Lˣ)
    {ϖ : O} (hϖ : Irreducible ϖ)
    (einf : Algebra.adjoin O {((u⁻¹ : Lˣ) : L)} ≃ₐ[O] Polynomial O)
    (hfin : Module.Finite (Algebra.adjoin O {((u⁻¹ : Lˣ) : L)}) (infinityChart O u)) :
    ¬ IsUnit (algebraMap O (infinityChart O u) ϖ) := by
  intro hunit
  let Ainf := Algebra.adjoin O {((u⁻¹ : Lˣ) : L)}
  have _ : Algebra.IsIntegral Ainf (infinityChart O u) := Algebra.IsIntegral.of_finite Ainf _
  let v : infinityChart O u := ↑hunit.unit⁻¹
  obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := Ainf) v
  let n := p.natDegree
  have h0 := congrArg (fun z : infinityChart O u ↦ algebraMap O _ ϖ ^ n * z) hp_eval
  rw [mul_zero] at h0
  have hvϖ : algebraMap O (infinityChart O u) ϖ * v = 1 := hunit.unit.mul_inv
  have hsum : (∑ i ∈ Finset.range (n + 1),
      algebraMap Ainf (infinityChart O u) (p.coeff i) *
        algebraMap O (infinityChart O u) ϖ ^ (n - i)) = 0 := by
    calc (∑ i ∈ Finset.range (n + 1),
          algebraMap Ainf (infinityChart O u) (p.coeff i) *
            algebraMap O (infinityChart O u) ϖ ^ (n - i))
        = ∑ i ∈ Finset.range (n + 1),
            algebraMap O (infinityChart O u) ϖ ^ n *
              (algebraMap Ainf (infinityChart O u) (p.coeff i) * v ^ i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : algebraMap O (infinityChart O u) ϖ ^ n * v ^ i =
              algebraMap O (infinityChart O u) ϖ ^ (n - i) *
                (algebraMap O (infinityChart O u) ϖ * v) ^ i := by
            rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
          rw [mul_left_comm (algebraMap O _ ϖ ^ n), hpow, hvϖ, one_pow, mul_one]
      _ = algebraMap O (infinityChart O u) ϖ ^ n *
            Polynomial.eval₂ (algebraMap Ainf (infinityChart O u)) v p := by
          rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      _ = 0 := h0
  have hAinf_eq : algebraMap Ainf (infinityChart O u)
      (∑ i ∈ Finset.range (n + 1), p.coeff i * algebraMap O Ainf ϖ ^ (n - i)) = 0 := by
    rw [map_sum (algebraMap Ainf (infinityChart O u))]
    convert hsum using 2 with i _
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply O Ainf (infinityChart O u)]
  have hinj : Function.Injective (algebraMap Ainf (infinityChart O u)) := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : infinityChart O u ↦ (z : L)) h)
  have hzero := hinj (hAinf_eq.trans (map_zero _).symm)
  have heval0 := congrArg (fun f : Ainf ↦ Polynomial.evalRingHom (0 : O) (einf f)) hzero
  rw [map_sum, map_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero,
    mul_one, map_zero, map_zero] at heval0
  have hlead : Polynomial.evalRingHom (0 : O) (einf (p.coeff n)) = 1 := by
    have hp1 : p.coeff n = 1 := hp_monic.leadingCoeff
    rw [hp1, map_one, map_one]
  have hϖe : Polynomial.evalRingHom (0 : O) (einf (algebraMap O Ainf ϖ)) = ϖ := by
    dsimp only [Ainf]; rw [einf.commutes]; simp
  have hsplit : (∑ i ∈ Finset.range n, Polynomial.evalRingHom (0 : O) (einf (p.coeff i)) * ϖ ^ (n - i)) + 1 = 0 := by
    simpa [map_mul, map_pow, hϖe, hlead] using heval0
  have hdvd : ϖ ∣ ∑ i ∈ Finset.range n, Polynomial.evalRingHom (0 : O) (einf (p.coeff i)) * ϖ ^ (n - i) :=
    Finset.dvd_sum fun i hi ↦ dvd_mul_of_dvd_right
      (dvd_pow_self ϖ (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne') _
  have hϖ1 : ϖ ∣ 1 := by
    rw [← (eq_neg_of_add_eq_zero_right hsplit).symm]
    exact hdvd.neg_right
  exact hϖ.not_isUnit (isUnit_of_dvd_one hϖ1)

end SpecialFiberHelpers

end Lib.HilbertModularForms.Geometry.Classical.X1
