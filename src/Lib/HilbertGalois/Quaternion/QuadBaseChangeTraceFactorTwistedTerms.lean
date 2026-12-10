module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLocalWrap
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorProj
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorRestricted2
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedLoc
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedSupp
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorTwistedTorus
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorUnfold
import Lib.HilbertGalois.Quaternion.IndefTraceMatchSpan
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorBaseTorus
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorClass
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorPlaces
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorUnramMax
import Mathlib.Tactic.Lemma

/-!
# Local helpers and local twisted orbital terms for `QuadBaseChangeTraceFactor`

* `placesAboveFinset`, `exists_finset_twisted_good_places`: finite sets of places above `S` and
  all bad/ramified/support places.
* `splitLocTwistedOrbitalTerm`, `nonSplitLocTwistedOrbitalTerm`, `twistedLocOrbitalTerm`:
  local twisted orbital integrals at split and non-split places.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

section LocalHelpers

lemma heq_ndrec {α : Type} {P : α → Type} {a b : α} (e : a = b) (x : P a) :
    HEq (e ▸ x) x := by subst e; rfl

lemma diagEmb_inj {K : Type} [Field K] [NumberField K] :
    Function.Injective (diagEmb (F := K)) := fun _ _ h ↦
  Units.ext (Matrix.ext fun i j ↦ algebraMap_finAdele_injective (F := K)
    (by simpa [diagEmb] using congrFun (congrFun (congrArg (fun u : GL (Fin 2) (New.𝔸f K) ↦ u.1) h) i) j))

lemma finite_evalGL_not_mem_localIntGL {K : Type} [Field K] [NumberField K]
    (g : GL (Fin 2) (New.𝔸f K)) :
    {v : New.FinPlace K | evalGL v g ∉ New.localIntGL (Fin 2) v}.Finite := by
  have hint (h : GL (Fin 2) (New.𝔸f K)) (i j : Fin 2) :
      {v : New.FinPlace K | (evalGL v h).1 i j ∉ New.LocInt v}.Finite :=
    Filter.eventually_cofinite.mp (by filter_upwards [(h.1 i j).2] with v hv; exact hv)
  refine ((Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦ hint g i j).union
    (Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦ hint g⁻¹ i j)).subset fun v hv ↦ ?_
  by_contra hnot
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hnot
  exact hv (New.mem_intGL.mpr ⟨fun i j ↦ not_not.mp (hnot.1 i j),
    fun i j ↦ by simpa [← map_inv] using not_not.mp (hnot.2 i j)⟩)

lemma scalar_mem_localIntGL_of_val_eq_one {K : Type} [Field K] [NumberField K]
    (v : New.FinPlace K) {c : (New.LocField v)ˣ} (hc : Valued.v (c : New.LocField v) = 1) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) c ∈ New.localIntGL (Fin 2) v :=
  (mem_localIntGL_iff_det_factor v _).mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.coe_scalar, hc],
     by simp [hc]⟩

lemma isLocalTestFn_shift_scalar {K : Type} [Field K] [NumberField K] {v : New.FinPlace K}
    {U : Subgroup (GL (Fin 2) (New.LocField v))} {φ : GL (Fin 2) (New.LocField v) → ℂ}
    (hφ : IsLocalTestFn U φ) (c : (New.LocField v)ˣ) :
    IsLocalTestFn U (fun g ↦ φ (Matrix.GeneralLinearGroup.scalar (Fin 2) c * g)) := by
  let s := Matrix.GeneralLinearGroup.scalar (Fin 2) c
  refine ⟨fun u hu g ↦ by dsimp only; rw [← mul_assoc, ← scalar_comm_gl2_factor c u, mul_assoc, hφ.1 u hu],
    fun u hu g ↦ by dsimp only; rw [← mul_assoc, hφ.2.1 u hu], ?_⟩
  let e : (GL (Fin 2) (New.LocField v) ⧸ U) ≃ (GL (Fin 2) (New.LocField v) ⧸ U) :=
    ⟨Quotient.lift (fun x ↦ QuotientGroup.mk (s * x)) fun _ _ h ↦
        QuotientGroup.eq.mpr (by simpa [mul_assoc] using QuotientGroup.leftRel_apply.mp h),
     Quotient.lift (fun x ↦ QuotientGroup.mk (s⁻¹ * x)) fun _ _ h ↦
        QuotientGroup.eq.mpr (by simpa [mul_assoc] using QuotientGroup.leftRel_apply.mp h),
     Quotient.ind fun _ ↦ by change QuotientGroup.mk (s⁻¹ * (s * _)) = _; simp,
     Quotient.ind fun _ ↦ by change QuotientGroup.mk (s * (s⁻¹ * _)) = _; simp⟩
  refine (hφ.2.2.preimage e.injective.injOn).subset fun q _ ↦ ?_
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U (s * q.out)
  have hmk : e q = QuotientGroup.mk (s * q.out) := by nth_rw 1 [← QuotientGroup.out_eq' q]; rfl
  change φ (e q).out ≠ 0; rwa [hmk, hk, hφ.2.1 k.1 k.2]

lemma isLocalTestFn_comp_mulEquiv {K₁ K₂ : Type} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] {v₁ : New.FinPlace K₁} {v₂ : New.FinPlace K₂}
    (e : GL (Fin 2) (New.LocField v₁) ≃* GL (Fin 2) (New.LocField v₂))
    {U₁ : Subgroup (GL (Fin 2) (New.LocField v₁))}
    {U₂ : Subgroup (GL (Fin 2) (New.LocField v₂))}
    (hU : ∀ g, g ∈ U₁ ↔ e g ∈ U₂) {φ : GL (Fin 2) (New.LocField v₂) → ℂ}
    (hφ : IsLocalTestFn U₂ φ) : IsLocalTestFn U₁ (fun g ↦ φ (e g)) := by
  refine ⟨fun u hu g ↦ by dsimp only; rw [map_mul, hφ.1 _ ((hU u).mp hu)],
    fun u hu g ↦ by dsimp only; rw [map_mul, hφ.2.1 _ ((hU u).mp hu)], ?_⟩
  let eqQ : (GL (Fin 2) (New.LocField v₁) ⧸ U₁) ≃ (GL (Fin 2) (New.LocField v₂) ⧸ U₂) :=
    ⟨Quotient.lift (fun x ↦ QuotientGroup.mk (e x)) fun _ _ h ↦ QuotientGroup.eq.mpr
        (by have := (hU _).mp (QuotientGroup.leftRel_apply.mp h); rwa [map_mul, map_inv] at this),
     Quotient.lift (fun x ↦ QuotientGroup.mk (e.symm x)) fun _ _ h ↦ QuotientGroup.eq.mpr
        ((hU _).mpr (by simpa [map_mul, map_inv] using QuotientGroup.leftRel_apply.mp h)),
     Quotient.ind fun _ ↦ by change QuotientGroup.mk _ = _; simp,
     Quotient.ind fun _ ↦ by change QuotientGroup.mk _ = _; simp⟩
  refine (hφ.2.2.preimage eqQ.injective.injOn).subset fun q _ ↦ ?_
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U₂ (e q.out)
  have hmk : eqQ q = QuotientGroup.mk (e q.out) := by nth_rw 1 [← QuotientGroup.out_eq' q]; rfl
  change φ (eqQ q).out ≠ 0; rwa [hmk, hk, hφ.2.1 k.1 k.2]

lemma splitLocGLEquivAt_mem_localK1_iff {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰)
    {v : New.FinPlace F} {w : New.FinPlace (quadExtField F d)}
    (hb : w.below F = v) (hr : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hq : w.q = v.q)
    (g : GL (Fin 2) (New.LocField v)) :
    splitLocGLEquivAt F hb hr hq g ∈ localK1 (quadExtLevel F d 𝔫) w ↔ g ∈ localK1 𝔫 v := by
  subst hb; exact mem_localK1_quadExt_iff_split F 𝔫 hr hq g

lemma splitLocGLEquivAt_mem_localIntGL_iff {d : ℕ}
    {v : New.FinPlace F} {w : New.FinPlace (quadExtField F d)}
    (hb : w.below F = v) (hr : w.asIdeal.ramificationIdx (𝓞 F) = 1) (hq : w.q = v.q)
    (g : GL (Fin 2) (New.LocField v)) :
    splitLocGLEquivAt F hb hr hq g ∈ New.localIntGL (Fin 2) w ↔ g ∈ New.localIntGL (Fin 2) v := by
  subst hb
  rw [mem_localIntGL_iff_det_factor, mem_localIntGL_iff_det_factor]
  have hv := v_splitLocRingEquivFactor F hr hq
  have hdet : ((splitLocGLEquivAt F rfl hr hq g).det : New.LocField w) =
      splitLocRingEquivFactor F hr hq (g.det : New.LocField (w.below F)) := by
    change ((Matrix.GeneralLinearGroup.map (splitLocRingEquivFactor F hr hq).toRingHom g).det :
      New.LocField w) = _
    rw [Matrix.GeneralLinearGroup.map_det, Units.coe_map]; rfl
  exact and_congr (forall₂_congr fun i j ↦ by rw [← hv (g.1 i j)]; rfl) (by rw [hdet, hv])

lemma evalGL_quadSigmaGL2Adele {d : ℕ} {w w' : New.FinPlace (quadExtField F d)}
    (hw : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w')
    (t : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
    evalGL w (quadSigmaGL2Adele F d t) =
      Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hw) (evalGL w' t) :=
  Units.ext (Matrix.ext fun i j ↦ New.adeleMap_apply _ hw (t.1 i j))

lemma evalGL_split_sigma_cancel {d : ℕ} {v : New.FinPlace F}
    {w₁ w₂ : New.FinPlace (quadExtField F d)} (hb₁ : w₁.below F = v) (hb₂ : w₂.below F = v)
    (hr₁ : w₁.asIdeal.ramificationIdx (𝓞 F) = 1) (hq₁ : w₁.q = v.q)
    (hr₂ : w₂.asIdeal.ramificationIdx (𝓞 F) = 1) (hq₂ : w₂.q = v.q)
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (t : GL (Fin 2) (New.𝔸f (quadExtField F d))) :
    (splitLocGLEquivAt F hb₁ hr₁ hq₁).symm (evalGL w₁ (quadSigmaGL2Adele F d t)) =
      (splitLocGLEquivAt F hb₂ hr₂ hq₂).symm (evalGL w₂ t) := by
  let E₁ := splitLocGLEquivAt F hb₁ hr₁ hq₁; let E₂ := splitLocGLEquivAt F hb₂ hr₂ hq₂
  let g := E₂.symm (evalGL w₂ t); have hg : evalGL w₂ t = E₂ g := (E₂.apply_symm_apply _).symm
  apply E₁.injective; rw [E₁.apply_symm_apply, evalGL_quadSigmaGL2Adele F hwσ]; nth_rw 1 [hg]
  change Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) (E₂ g) = E₁ g
  rw [show E₁ g = Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) hb₁) g
        by subst hb₁; rfl,
      show E₂ g = Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) hb₂) g
        by subst hb₂; rfl]
  refine Units.ext (Matrix.ext fun i j ↦ ?_); subst hb₁
  exact locSigma_comp_splitLocMap F hb₂.symm hwσ (g.1 i j)

lemma split_norm_rel {d : ℕ} {v : New.FinPlace F} {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hb₁ : w₁.below F = v) (hb₂ : w₂.below F = v)
    (hr₁ : w₁.asIdeal.ramificationIdx (𝓞 F) = 1) (hq₁ : w₁.q = v.q)
    (hr₂ : w₂.asIdeal.ramificationIdx (𝓞 F) = 1) (hq₂ : w₂.q = v.q)
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {δ : GL (Fin 2) F} {γ : GL (Fin 2) (quadExtField F d)}
    (hnorm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ) :
    (splitLocGLEquivAt F hb₁ hr₁ hq₁).symm (evalGL w₁ (diagEmb γ)) *
      (splitLocGLEquivAt F hb₂ hr₂ hq₂).symm (evalGL w₂ (diagEmb γ)) = evalGL v (diagEmb δ) := by
  rw [← evalGL_split_sigma_cancel F hb₁ hb₂ hr₁ hq₁ hr₂ hq₂ hwσ (diagEmb γ), ← map_mul,
    ← diagEmb_quadSigmaGL2, ← map_mul, ← map_mul,
    show γ * quadSigmaGL2 F d γ = quadTwistedNormGL2 F d γ from rfl, hnorm]
  apply (splitLocGLEquivAt F hb₁ hr₁ hq₁).injective
  rw [(splitLocGLEquivAt F hb₁ hr₁ hq₁).apply_symm_apply]; subst hb₁
  refine Units.ext (Matrix.ext fun i j ↦
    (congrFun (congrArg DFunLike.coe
      (New.adeleMap_algebraMap (algebraMap F (quadExtField F d)) (δ.1 i j))) w₁).symm.trans
    (New.adeleMap_apply (algebraMap F (quadExtField F d))
      (rfl : w₁.comap (algebraMap F (quadExtField F d)) = w₁.below F)
      (algebraMap F (New.𝔸f F) (δ.1 i j))))

lemma nonsplit_norm_rel {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {δ : GL (Fin 2) F} {γ : GL (Fin 2) (quadExtField F d)}
    (hnorm : quadTwistedNormGL2 F d γ = Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ) :
    Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)
      (evalGL (w.below F) (diagEmb δ)) =
      evalGL w (diagEmb γ) *
        Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
          (evalGL w (diagEmb γ)) := by
  rw [← evalGL_quadSigmaGL2Adele F hwσ, ← diagEmb_quadSigmaGL2, ← map_mul, ← map_mul,
    show γ * quadSigmaGL2 F d γ = quadTwistedNormGL2 F d γ from rfl, hnorm]
  refine Units.ext (Matrix.ext fun i j ↦
    (New.adeleMap_apply (algebraMap F (quadExtField F d))
      (rfl : w.comap (algebraMap F (quadExtField F d)) = w.below F)
      (algebraMap F (New.𝔸f F) (δ.1 i j))).symm.trans
    (congrFun (congrArg DFunLike.coe
      (New.adeleMap_algebraMap (algebraMap F (quadExtField F d)) (δ.1 i j))) w))

end LocalHelpers

section Finsets

/-- Finite set of all finite places of `quadExtField F d` lying above `S : Finset (New.FinPlace F)`. -/
def placesAboveFinset {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (S : Finset (New.FinPlace F)) : Finset (New.FinPlace (quadExtField F d)) :=
  have _ : IsGalois F (quadExtField F d) := isGalois_quadExtField F d
  (show {w : New.FinPlace (quadExtField F d) | w.below F ∈ S}.Finite by
    rw [show {w : New.FinPlace (quadExtField F d) | w.below F ∈ S} =
      ⋃ v ∈ S, {w | w.below F = v} by ext; simp]
    refine S.finite_toSet.biUnion fun v _ ↦ ?_
    obtain ⟨w, hw⟩ := New.FinPlace.comap_surjective (algebraMap F (quadExtField F d)) v
    have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w
    change w.below F = v at hw; rw [h2, hw] at hmul
    exact Set.finite_of_ncard_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; omega).toFinset

lemma mem_placesAboveFinset {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (S : Finset (New.FinPlace F)) (w : New.FinPlace (quadExtField F d)) :
    w ∈ placesAboveFinset F h2 S ↔ w.below F ∈ S := by simp [placesAboveFinset]

/-- Existence of a finite set `S ⊆ New.FinPlace F` containing `S₀.below`, `quadRamSet F d`,
and all bad/ramified/support places for `δ, γ, 𝔫, s`. -/
lemma exists_finset_twisted_good_places [NumberField.IsTotallyReal F] {d : ℕ}
    (δ : GL (Fin 2) F) (hδ : IsTotallyImaginaryElliptic δ) (γ : GL (Fin 2) (quadExtField F d))
    (𝔫 : (Ideal (𝓞 F))⁰) (s : (New.𝔸f (quadExtField F d))ˣ)
    (S₀ : Finset (New.FinPlace (quadExtField F d))) :
    ∃ S : Finset (New.FinPlace F), (∀ w ∈ S₀, w.below F ∈ S) ∧
      (∀ v ∈ quadRamSet F d, v ∈ S) ∧ (∀ v, v.asIdeal ∣ 𝔫.1 → v ∈ S) ∧
      (∀ v, evalGL v (diagEmb δ) ∉ New.localIntGL (Fin 2) v → v ∈ S) ∧
      (∀ v, Valued.v (2 : New.LocField v) ≠ 1 → v ∈ S) ∧
      (∀ v, Valued.v ((evalGL v (diagEmb δ)).1.trace ^ 2 -
        4 * ((evalGL v (diagEmb δ)).det : New.LocField v)) ≠ 1 → v ∈ S) ∧
      (∀ w : New.FinPlace (quadExtField F d),
        evalGL w (diagEmb γ) ∉ New.localIntGL (Fin 2) w → w.below F ∈ S) ∧
      (∀ w : New.FinPlace (quadExtField F d), Valued.v (s.1 w) ≠ 1 → w.below F ∈ S) := by
  have hfin_ae (x : F) (hx : x ≠ 0) :
      {v : New.FinPlace F | Valued.v (algebraMap F (New.LocField v) x) ≠ 1}.Finite :=
    (New.finite_setOf_valued_val_ne_one (New.principalIdele (Units.mk0 x hx))).subset fun v hv ↦ by
      change Valued.v (algebraMap F (New.𝔸f F) x v) ≠ 1; rwa [FiniteAdeleRing.algebraMap_apply]
  have hfin_2 : {v : New.FinPlace F | Valued.v (2 : New.LocField v) ≠ 1}.Finite :=
    (hfin_ae 2 two_ne_zero).subset fun v hv ↦ by simpa [map_ofNat] using hv
  have hfin_Δ : {v : New.FinPlace F | Valued.v ((evalGL v (diagEmb δ)).1.trace ^ 2 -
      4 * ((evalGL v (diagEmb δ)).det : New.LocField v)) ≠ 1}.Finite :=
    (hfin_ae (δ.1.trace ^ 2 - 4 * (δ.det : F)) (sub_ne_zero.mpr (reg_of_isTotallyImaginaryElliptic hδ).1)).subset
      fun v hv ↦ by
        have h1 (a : F) : adeleEvalRingHom v (algebraMap F (New.𝔸f F) a) =
            algebraMap F (New.LocField v) a := FiniteAdeleRing.algebraMap_apply (𝓞 F) F a v
        simpa [evalGL, diagEmb, Matrix.trace_fin_two, Matrix.GeneralLinearGroup.val_det_apply,
          Matrix.det_fin_two, h1, map_sub, map_pow, map_mul, map_ofNat] using hv
  refine ⟨S₀.image (New.FinPlace.below F) ∪ (quadRamSet_finite F d).toFinset ∪
      (Ideal.finite_factors (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2) :
        {v : New.FinPlace F | v.asIdeal ∣ 𝔫.1}.Finite).toFinset ∪
      (finite_evalGL_not_mem_localIntGL (diagEmb δ)).toFinset ∪ hfin_2.toFinset ∪ hfin_Δ.toFinset ∪
      ((finite_evalGL_not_mem_localIntGL (diagEmb γ)).image (New.FinPlace.below F)).toFinset ∪
      ((New.finite_setOf_valued_val_ne_one s).image (New.FinPlace.below F)).toFinset,
    fun w hw ↦ by
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, hw, rfl⟩)))))),
    fun v hv ↦ by simp only [Finset.mem_union, Set.Finite.mem_toFinset]; tauto,
    fun v hv ↦ by simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; tauto,
    fun v hv ↦ by simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; tauto,
    fun v hv ↦ by simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; tauto,
    fun v hv ↦ by simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; tauto,
    fun w hw ↦ by
      simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_image, Set.mem_ofPred_eq]
      exact Or.inl (Or.inr ⟨_, hw, rfl⟩),
    fun w hw ↦ by
      simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_image, Set.mem_ofPred_eq]
      exact Or.inr ⟨_, hw, rfl⟩⟩

end Finsets

section LocalTwistedTerms

abbrev isSplitPlace {d : ℕ} (v : New.FinPlace F) : Prop :=
  ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
    New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂ ∧ w₁.q = v.q ∧ w₂.q = v.q ∧
    w₁.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ w₂.asIdeal.ramificationIdx (𝓞 F) = 1 ∧
    ∀ w : New.FinPlace (quadExtField F d), w.below F = v → w = w₁ ∨ w = w₂

lemma nonSplitWitness {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {v : New.FinPlace F} (hv : ¬ isSplitPlace F (d := d) v) :
    ∃ w : New.FinPlace (quadExtField F d), w.below F = v ∧
      New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w ∧
      (w.q = v.q ^ 2 ∨ w.asIdeal.ramificationIdx (𝓞 F) = 2) ∧
      ∀ w' : New.FinPlace (quadExtField F d), w'.below F = v → w' = w :=
  (quadExt_place_dichotomy F h2 hσ v).resolve_left hv

/-- Split local twisted orbital integral at `v` with split places `(w₁, w₂)` above `v`. -/
def splitLocTwistedOrbitalTerm {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d))
    (s : (New.𝔸f (quadExtField F d))ˣ)
    (f₀ : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    {v : New.FinPlace F} {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hb₁ : w₁.below F = v) (hr₁ : w₁.asIdeal.ramificationIdx (𝓞 F) = 1) (hq₁ : w₁.q = v.q)
    (hb₂ : w₂.below F = v) (hr₂ : w₂.asIdeal.ramificationIdx (𝓞 F) = 1) (hq₂ : w₂.q = v.q) : ℂ :=
  let E₁ := splitLocGLEquivAt F hb₁ hr₁ hq₁; let E₂ := splitLocGLEquivAt F hb₂ hr₂ hq₂
  let γ₁ := E₁.symm (evalGL w₁ (diagEmb γ)); let γ₂ := E₂.symm (evalGL w₂ (diagEmb γ))
  let z₁ := Units.map (splitLocRingEquivAt F hb₁ hr₁ hq₁).symm.toRingHom.toMonoidHom
    (Units.map (adeleEvalRingHom (K := quadExtField F d) w₁).toMonoidHom s)
  let z₂ := Units.map (splitLocRingEquivAt F hb₂ hr₂ hq₂).symm.toRingHom.toMonoidHom
    (Units.map (adeleEvalRingHom (K := quadExtField F d) w₂).toMonoidHom s)
  let Z := splitTwistedZ F γ₁ γ₂; let K := (localK1 𝔫 v).prod (localK1 𝔫 v)
  ∑' q : DoubleCoset.Quotient (Z : Set _) (K : Set _),
    commensIndex (maxCompactSubgroup Z) (Z ⊓ K.map (MulAut.conj q.out).toMonoidHom) *
      (f₀ w₁ (E₁ (Matrix.GeneralLinearGroup.scalar (Fin 2) z₁⁻¹ * (q.out.1⁻¹ * γ₁ * q.out.2))) *
        f₀ w₂ (E₂ (Matrix.GeneralLinearGroup.scalar (Fin 2) z₂⁻¹ * (q.out.2⁻¹ * γ₂ * q.out.1))))

/-- Non-split local twisted orbital integral at `w` above `v`. -/
def nonSplitLocTwistedOrbitalTerm {d : ℕ} (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d))
    (s : (New.𝔸f (quadExtField F d))ˣ)
    (f₀ : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) : ℂ :=
  let γ_w := evalGL w (diagEmb γ)
  let z_w := Units.map (adeleEvalRingHom (K := quadExtField F d) w).toMonoidHom s
  let Z := nonSplitTwistedZ F hwσ γ_w; let K := localK1 (quadExtLevel F d 𝔫) w
  ∑' q : DoubleCoset.Quotient (Z : Set _) (K : Set _),
    commensIndex (maxCompactSubgroup Z) (Z ⊓ K.map (MulAut.conj q.out).toMonoidHom) *
      f₀ w (Matrix.GeneralLinearGroup.scalar (Fin 2) z_w⁻¹ *
        (q.out⁻¹ * γ_w * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) q.out))

/-- Local twisted orbital term at `v : New.FinPlace F`, branching on `quadExt_place_dichotomy`. -/
def twistedLocOrbitalTerm {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (γ : GL (Fin 2) (quadExtField F d)) (s : (New.𝔸f (quadExtField F d))ˣ)
    (f₀ : ∀ w : New.FinPlace (quadExtField F d), GL (Fin 2) (New.LocField w) → ℂ)
    (v : New.FinPlace F) : ℂ :=
  if h : isSplitPlace F (d := d) v then
    let hs := h.choose_spec.choose_spec
    splitLocTwistedOrbitalTerm F 𝔫 γ s f₀ hs.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.1
      hs.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.1
  else nonSplitLocTwistedOrbitalTerm F 𝔫 γ s f₀ (nonSplitWitness F h2 hσ h).choose_spec.2.1

end LocalTwistedTerms

end Lib.HilbertGalois
