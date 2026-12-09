module

public import Lib.HilbertGalois.Carayol.CarayolComplexBFibre
public import Lib.HilbertGalois.Carayol.CarayolQuatActionProps
public import Lib.HilbertGalois.Carayol.CarayolSimilModuliPoint
import Lib.HilbertGalois.Carayol.CarayolComplexBSignatureTrace
import Lib.HilbertGalois.Carayol.CarayolTangentCMAction
import Lib.HilbertGalois.Carayol.CarayolTangentLieChart
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower

/-!
# Complex Signature Transport

Transports joint `𝓞 E_d × 𝒪`-traces (`carayol_complex_fibre_trace_eq`) and the exact
`(2, 2)` at `τ₀` / `(0, 4)` at `τ ≠ τ₀` `E_d`-signature (`carayol_complex_fibre_signature`)
from a dense family of complex `η`-points to every complex point `x` of `S` over `cmEmbAt F d τ₀`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Submodule Matrix
open scoped NumberField ComplexOrder Matrix Polynomial
open New (AddObj FinComplexSpace Uniformisation IsLieChart IsEtaleChart IsGroupBaseChange IsSqZeroExt
  IsInfinitesimal PointFn.ofSection LandsIn IsDenseFamily specMap atGeneric IsJet isJet_comp_iff
  tangentCoords stalk_eq_zero_of_dense)
open New.PointFn (isRegularOn_ofSection)
open CommRingCat (ofHom)
open TrivSqZeroExt (fstHom inr snd algebraMap_eq_inl snd_sum)

namespace Lib.HilbertGalois.Carayol
section ChartEquivQuat
/-- Simultaneous derivative linear equivalence `V ≃ₗ[ℂ] Fin d → ℂ` for a Lie chart carrying
both an `O`-module action and an auxiliary `Q`-endomorphism action. -/
theorem carayol_uniformisation_chartLinearEquiv_quat {S : Scheme} {V : Type}
    {A : Over (Spec (CommRingCat.of ℂ))} [FinComplexSpace V] [AddObj A] (u : Uniformisation A V)
    {O Q : Type} {d : ℕ} [CommRing O] [New.ModuleObj O A] {F : O → V →L[ℂ] V}
    (hF : ∀ a w, u.expMap (F a w) = a • u.expMap w) {FQ : Q → V →L[ℂ] V} {actA : Q → (A ⟶ A)}
    (hFQ : ∀ q w, u.expMap (FQ q w) = u.expMap w ≫ actA q) {𝒜 : Over S} [AddObj 𝒜] [New.ModuleObj O 𝒜]
    {act𝒜 : Q → (𝒜 ⟶ 𝒜)} {s : Spec (CommRingCat.of ℂ) ⟶ S} {U : 𝒜.left.Opens} {z : Fin d → Γ(𝒜.left, U)}
    {m : O → Matrix (Fin d) (Fin d) ℂ} {mQ : Q → Matrix (Fin d) (Fin d) ℂ}
    {p : (Over.map s).obj A ⟶ 𝒜} (h_lieChart : IsLieChart (ι := Fin d) 𝒜 s U z m)
    (h_bc : IsGroupBaseChange (R := O) s p)
    (h_act_pt : ∀ {q : Q} {y : Over.mk (specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ))) ⟶ A},
      h_bc.pointEquiv (y ≫ actA q) = h_bc.pointEquiv y ≫ act𝒜 q)
    (hmQ : ∀ {y : Over.mk (specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ s) ⟶ 𝒜},
      IsInfinitesimal (ofHom (fstHom ℂ ℂ ℂ).toRingHom) y → ∀ q : Q,
      tangentCoords z (y ≫ act𝒜 q) = (mQ q).map (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) *ᵥ tangentCoords z y)
    (hd : Module.finrank ℂ V = d) :
    ∃ D : V ≃ₗ[ℂ] Fin d → ℂ, (∀ a v, D (F a v) = m a *ᵥ D v) ∧ (∀ q v, D (FQ q v) = mQ q *ᵥ D v) := by
  obtain ⟨h_hol₀, -⟩ := u.immersive 0; obtain ⟨h_etale, h_chart⟩ := h_lieChart
  choose τ₀ jet using fun v : V ↦ h_hol₀.exists_isJet (M := ℂ) (.applyₗ v)
  let τ (v : V) : Over.mk (specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ))) ⟶ A :=
    Over.homMk (τ₀ v) (by simpa [specMap] using (jet v).comp_base_eq fun w ↦ (u.expMap w).w)
  have zero_p : (AddMonObj.zero (X := A)).left ≫ p.left = s ≫ (AddMonObj.zero (X := 𝒜)).left := by
    have h := h_bc.pullSection_comp 0; rw [map_zero] at h; simpa [Hom.zero_def] using h
  have zero_mem : LandsIn (s ≫ (AddMonObj.zero (X := 𝒜)).left) U := by
    simpa [Hom.zero_def] using (h_chart (Spec.map_id _ =≫ s)).left
  have h_sec : specMap (fstHom ℂ ℂ ℂ).toRingHom ≫ specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) = 𝟙 _ := by
    rw [specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact (congrArg (fun φ ↦ Spec.map (ofHom φ)) (RingHom.ext fun _ ↦ rfl)).trans (Spec.map_id _)
  have h_inf (v : V) : IsInfinitesimal (ofHom (fstHom ℂ ℂ ℂ).toRingHom) (h_bc.pointEquiv (τ v)) := by
    refine Over.OverMorphism.ext (((jet v).fst_comp =≫ p.left).trans ?_)
    change (u.expMap 0).left ≫ p.left = (specMap (fstHom ℂ ℂ ℂ).toRingHom ≫
      specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ s) ≫ (AddMonObj.zero (X := 𝒜)).left
    rw [map_zero, Hom.zero_def]; change (𝟙 _ ≫ (AddMonObj.zero (X := A)).left) ≫ p.left = _
    rw [Category.id_comp, zero_p, ← Category.assoc, h_sec, Category.id_comp]
  let D₀ : V →ₗ[ℂ] Fin d → ℂ := LinearMap.pi fun j ↦
    (fderiv ℂ (fun w ↦ PointFn.ofSection (z j) _ (atGeneric u.expMap w ≫ p.left)) 0).toLinearMap
  have dv_eq (v : V) : tangentCoords z (h_bc.pointEquiv (τ v)) = inr ∘ D₀ v := by
    simp [isRegularOn_ofSection _ _, tangentCoords, τ, zero_p, D₀, (jet v).comp_hom _ U,
      IsGroupBaseChange.pointEquiv, zero_mem, funext_iff, Hom.zero_def, algebraMap_eq_inl]
  have D₀_inj : Function.Injective D₀ := (injective_iff_map_eq_zero _).mpr fun v hv ↦
    (u.isHolomorphicImmersionAt_of_isPullback h_bc.isPullback 0).2 v <| by
      have τ_zero : h_bc.pointEquiv (τ v) = 0 :=
        h_etale.eq_zero_of_tangentCoords_eq_zero (h_chart rfl).left (h_inf v) (by simp [dv_eq, hv])
      have const : τ₀ v ≫ p.left = specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ atGeneric u.expMap 0 ≫ p.left :=
        (congrArg CommaMorphism.left τ_zero).trans (by simp [zero_p, Hom.zero_def])
      have h_jet_p := (jet v).comp_hom p.left; rwa [const] at h_jet_p
  let D : V ≃ₗ[ℂ] Fin d → ℂ := D₀.linearEquivOfInjective D₀_inj (by simpa using hd)
  have τ_comp {g : V →L[ℂ] V} {φ : A ⟶ A} (hg : ∀ w, u.expMap (g w) = u.expMap w ≫ φ) (v : V) : τ (g v) = τ v ≫ φ := by
    refine Over.OverMorphism.ext (((isJet_comp_iff g.hasFDerivAt (u.immersive (g 0)).1).mpr
      (by simpa [τ] using jet (g v))).unique ?_)
    have h_jet_φ := (jet v).comp_hom (τ := (τ v).left) φ.left
    rwa [show (fun w ↦ atGeneric u.expMap w ≫ φ.left) = fun w ↦ atGeneric u.expMap (g w) from funext fun w ↦ by
      change (u.expMap w).left ≫ φ.left = (u.expMap (g w)).left; rw [← Over.comp_left, ← hg]] at h_jet_φ
  have τ_F (a : O) (v : V) : τ (F a v) = a • τ v := by
    simpa [New.ModuleObj.comp_smul] using τ_comp (φ := a • 𝟙 A) (fun w ↦ by rw [New.ModuleObj.comp_smul, Category.comp_id, hF]) v
  refine ⟨D, fun a v ↦ ?_, fun q v ↦ ?_⟩
  · obtain ⟨h_act, -⟩ := (h_chart rfl).right (h_inf v)
    simpa [D, dv_eq, mulVec_eq_sum, snd_sum, ← map_smul, ← τ_F, funext_iff, algebraMap_eq_inl] using congrArg (fun c ↦ snd ∘ c) (h_act a)
  · have hq := hmQ (h_inf v) q; rw [← h_act_pt, ← τ_comp (hFQ q) v, dv_eq, dv_eq] at hq
    simpa [D, mulVec_eq_sum, snd_sum, funext_iff, algebraMap_eq_inl] using congrArg (fun c ↦ snd ∘ c) hq
end ChartEquivQuat
section TraceTransport
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
/-- Joint `(𝓞 E_d × 𝒪)`-trace transport from a dense family of complex `η`-points to every
complex point `x` of `S` over `cmEmbAt F d τ₀`. -/
theorem carayol_complex_fibre_trace_eq {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H} {Lev : Type} [AddCommGroup Lev]
    [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev} {S : Scheme} [IsReduced S]
    {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ) {ι : Type} [Finite ι]
    (η : ι → (Spec (CommRingCat.of ℂ) ⟶ S)) (hη : IsDenseFamily η)
    (hη_over : ∀ i, η i ≫ τ = specMap ((cmEmbAt F d τ₀).comp (algebraMap (𝓞 (cmCompositum F d)) (cmCompositum F d))))
    (z_η : ι → UpperHalfPlane) (u_η : ∀ i, Uniformisation (CarayolThetaObject.groupScheme (X := X) (η i)) (carayolTangentSpace F))
    (hu_cm : ∀ i (c : 𝓞 (cmCompositum F d)) v, (u_η i).expMap (carayolCMActionLin τ₀ d (z_η i) c v) = c • (u_η i).expMap v)
    (hu_quat : ∀ i (q : 𝒪.carrier) v, (u_η i).expMap (carayolQuatActionHom hindef d e₀ (z_η i)
      (quatMap (algebraMap F (cmCompositum F d)) q.val) v) = (u_η i).expMap v ≫ CarayolThetaObject.quatAct (X := X) (η i) q)
    (x : CarayolThetaObject X (Spec (CommRingCat.of ℂ)))
    (hx_over : x ≫ τ = specMap ((cmEmbAt F d τ₀).comp (algebraMap (𝓞 (cmCompositum F d)) (cmCompositum F d))))
    {V : Type} [FinComplexSpace V] (hd : Module.finrank ℂ V = carayolAbelianDim F) (u : Uniformisation x.groupScheme V)
    (Gc : 𝓞 (cmCompositum F d) →+* (V →L[ℂ] V)) (hGc : ∀ c w, u.expMap (Gc c w) = c • u.expMap w)
    (Fq : 𝒪.carrier → (V →L[ℂ] V)) (hFq : ∀ q w, u.expMap (Fq q w) = u.expMap w ≫ x.quatAct q)
    (c : 𝓞 (cmCompositum F d)) (q : 𝒪.carrier) (z₀ : UpperHalfPlane) :
    LinearMap.trace ℂ V ((Gc c).toLinearMap.comp (Fq q).toLinearMap) =
      LinearMap.trace ℂ (carayolTangentSpace F) ((carayolCMActionLin τ₀ d z₀ c).comp
        (carayolQuatActionHom hindef d e₀ z₀ (quatMap (algebraMap F (cmCompositum F d)) q.val)).toLinearMap) := by
  let E := cmCompositum F d; let pt : S := x (IsLocalRing.closedPoint ℂ); let B : CommRingCat := S.presheaf.stalk pt
  let s : Spec B ⟶ S := S.fromSpecStalk pt; let φ : B ⟶ CommRingCat.of ℂ := Scheme.stalkClosedPointTo x
  have hφ : Spec.map φ ≫ s = x := Scheme.Spec_stalkClosedPointTo_fromSpecStalk x
  obtain ⟨U, z, mE, mD, hmE, hmD, -⟩ := carayol_exists_lieChart_with_quatAct X s
  have trace_at (y : CarayolThetaObject X (Spec (CommRingCat.of ℂ))) {ψ : B ⟶ CommRingCat.of ℂ} (hψ : Spec.map ψ ≫ s = y)
      {W : Type} [FinComplexSpace W] (hW : Module.finrank ℂ W = carayolAbelianDim F) (u' : Uniformisation y.groupScheme W)
      (Gc' : 𝓞 E →+* (W →L[ℂ] W)) (hGc' : ∀ a w, u'.expMap (Gc' a w) = a • u'.expMap w)
      (Fq' : 𝒪.carrier → (W →L[ℂ] W)) (hFq' : ∀ q' w, u'.expMap (Fq' q' w) = u'.expMap w ≫ y.quatAct q') :
      LinearMap.trace ℂ W ((Gc' c).toLinearMap.comp (Fq' q).toLinearMap) = ψ.hom ((mE c * mD q).trace) := by
    have hmQ : ∀ {y₀ : Over.mk (specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ y) ⟶ X.total},
        IsInfinitesimal (ofHom (fstHom ℂ ℂ ℂ).toRingHom) y₀ → ∀ q' : 𝒪.carrier, tangentCoords z (y₀ ≫ X.quatAct q') =
          ((mD q').map ψ.hom).map (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) *ᵥ tangentCoords z y₀ := fun hy₀ q' ↦ by
      simpa [Matrix.map_map] using hmD (φ := ψ ≫ ofHom (algebraMap ℂ (TrivSqZeroExt ℂ ℂ))) (by rw [Spec.map_comp, Category.assoc, hψ]) hy₀ q'
    obtain ⟨D_eq, hD_cm, hD_q⟩ := carayol_uniformisation_chartLinearEquiv_quat u' hGc' hFq'
      (hmE hψ) y.isGroupBaseChange (fun {q' y₀} ↦ y.pointEquiv_quatAct q' y₀) hmQ hW
    rw [show LinearMap.trace ℂ W ((Gc' c).toLinearMap.comp (Fq' q).toLinearMap) = LinearMap.trace ℂ
        (Fin (carayolAbelianDim F) → ℂ) (((mE c * mD q).map ψ.hom).mulVecLin) from by
      rw [← LinearMap.trace_conj' _ D_eq]; congr 1; ext v k; simp [LinearEquiv.conj_apply, hD_cm, hD_q, Matrix.map_mul],
      LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _)]
    simp [Matrix.trace, Matrix.mulVec, dotProduct, Matrix.mul_apply, map_sum, map_mul]
  obtain ⟨ξ, hξ⟩ := carayol_two_mul_d_mul_trace_eq_emb hindef 𝒪 d e₀ c q
  let emb₀ : 𝓞 E →+* ℂ := (cmEmbAt F d τ₀).comp (algebraMap (𝓞 E) E); let τB : 𝓞 E →+* B := (Spec.preimage (s ≫ τ)).hom
  let diff : B := ((2 * d : ℕ) : B) * (mE c * mD q).trace - τB ξ
  have h_over_eval {ψ : B ⟶ CommRingCat.of ℂ} {t : Spec (CommRingCat.of ℂ) ⟶ S} (hψ : Spec.map ψ ≫ s = t)
      (ht : t ≫ τ = specMap emb₀) : ψ.hom (τB ξ) = emb₀ ξ := by
    simpa [τB, emb₀, specMap, Category.assoc] using congrArg (fun g : CommRingCat.of (𝓞 E) ⟶ CommRingCat.of ℂ ↦ g.hom ξ)
      (congrArg Spec.preimage (show (Spec.map ψ ≫ s) ≫ τ = specMap emb₀ from hψ.symm ▸ ht))
  have hdiff_zero : diff = 0 := stalk_eq_zero_of_dense hη diff fun ⟨i, ψ, hψ⟩ ↦ by
    let Fcm_i : 𝓞 E →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F) :=
      { toFun := fun a ↦ LinearMap.toContinuousLinearMap (carayolCMActionLin τ₀ d (z_η i) a)
        map_one' := by ext; simp [carayolCMActionLin, carayolCMActionFun_apply_eq]
        map_mul' := fun _ _ ↦ by ext; simp [carayolCMActionLin, carayolCMActionFun_apply_eq]; split_ifs <;> ring
        map_zero' := by ext; simp [carayolCMActionLin, carayolCMActionFun_apply_eq]
        map_add' := fun _ _ ↦ by ext; simp [carayolCMActionLin, carayolCMActionFun_apply_eq]; split_ifs <;> ring }
    have htr_i := trace_at (η i) hψ carayolComplexMatrix_finrank_complex (u_η i) Fcm_i (hu_cm i)
      (fun q' ↦ carayolQuatActionHom hindef d e₀ (z_η i) (quatMap (algebraMap F E) q'.val)) (hu_quat i)
    simp only [diff, map_sub, map_mul, map_natCast, h_over_eval hψ (hη_over i), htr_i.symm]
    exact sub_eq_zero.mpr (hξ (z_η i))
  have hφ_diff : ((2 * d : ℕ) : ℂ) * φ.hom ((mE c * mD q).trace) = emb₀ ξ := by
    have h0 := congrArg φ.hom hdiff_zero
    simp only [diff, map_sub, map_mul, map_natCast, map_zero, h_over_eval hφ hx_over, sub_eq_zero] at h0; exact h0
  have hd_pos : 0 < 2 * d := by have : d % 4 = 3 := Fact.out; omega
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne') <| by rw [trace_at x hφ hd u Gc hGc Fq hFq, hφ_diff]; exact (hξ z₀).symm
end TraceTransport
section SignatureDeduction
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
/-- Joint `𝓞 E_d`-eigenspace for an action `Gc : 𝓞 E_d →+* (V →L[ℂ] V)` at `σ : E_d →+* ℂ`. -/
def carayolEigenspace {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {V : Type}
    [FinComplexSpace V] (Gc : 𝓞 (cmCompositum F d) →+* (V →L[ℂ] V)) (σ : cmCompositum F d →+* ℂ) : Submodule ℂ V :=
  ⨅ c : 𝓞 (cmCompositum F d), Module.End.eigenspace (Gc c).toLinearMap (σ (c : cmCompositum F d))

private lemma exists_int_mul_mem_OE {E : Type} [Field E] [NumberField E] (x : E) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ y : 𝓞 E, (y : E) = (n : E) * x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 E) x
  have hbE : (b : E) ≠ 0 := Subtype.coe_ne_coe.mpr (nonZeroDivisors.ne_zero hb)
  let P : ℤ[X] := minpoly ℤ (b : E)
  have hPr : Polynomial.map (algebraMap ℤ ℚ) P = minpoly ℚ (b : E) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) ℚ (NumberField.RingOfIntegers.isIntegral_coe b)).symm
  have hP0 : P.coeff 0 ≠ 0 := fun h0 ↦ minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral (b : E)) hbE <| by
    rw [← hPr, Polynomial.coeff_map, h0, map_zero]
  have hdivX : (b : E) * Polynomial.aeval (b : E) P.divX = -(P.coeff 0 : E) := by
    have h0 := congrArg (Polynomial.aeval (b : E)) (Polynomial.X_mul_divX_add P)
    rw [minpoly.aeval, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h0; exact eq_neg_of_add_eq_zero_left h0
  refine ⟨-(P.coeff 0), neg_ne_zero.mpr hP0, a * Polynomial.aeval b P.divX, ?_⟩
  change (a : E) * (Polynomial.aeval b P.divX : E) = ((-(P.coeff 0) : ℤ) : E) * ((a : E) / (b : E))
  rw [show (Polynomial.aeval b P.divX : E) = Polynomial.aeval (b : E) P.divX from by simp [Polynomial.aeval_def]]
  push_cast; field_simp [hbE]; linear_combination (a : E) * hdivX

private lemma extend_ringHom_to_field {E V : Type} [Field E] [NumberField E] [FinComplexSpace V]
    (Gc : 𝓞 E →+* (V →L[ℂ] V)) : ∃ GcE : E →+* (V →ₗ[ℂ] V), ∀ c : 𝓞 E, GcE (c : E) = (Gc c).toLinearMap := by
  let GcL : 𝓞 E →+* (V →ₗ[ℂ] V) := ⟨⟨⟨fun c ↦ (Gc c).toLinearMap, by simp⟩, fun _ _ ↦ by simp⟩, by simp, fun _ _ ↦ by simp⟩
  have hint (k : ℤ) : GcL (k : 𝓞 E) = (k : ℂ) • 1 := by rw [map_intCast]; ext v; exact (Int.cast_smul_eq_zsmul ℂ k v).symm
  choose n hn y hy using fun x : E ↦ exists_int_mul_mem_OE x
  let f : E → V →ₗ[ℂ] V := fun x ↦ (n x : ℂ)⁻¹ • GcL (y x)
  have h_eq {x : E} {m : ℤ} {z : 𝓞 E} (hm : m ≠ 0) (hz : (z : E) = (m : E) * x) : f x = (m : ℂ)⁻¹ • GcL z := by
    have hmy : (m : 𝓞 E) * y x = (n x : 𝓞 E) * z := Subtype.ext <| by change (m : E) * (y x : E) = (n x : E) * (z : E); rw [hy x, hz]; ring
    have hmul : (m : ℂ) • GcL (y x) = (n x : ℂ) • GcL z := by simpa [map_mul, hint, smul_mul_assoc] using congrArg GcL hmy
    have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm; have hnC : (n x : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (hn x)
    calc f x = ((n x : ℂ)⁻¹ * (m : ℂ)⁻¹) • ((m : ℂ) • GcL (y x)) := by simp [f, smul_smul, hmC]
      _ = (m : ℂ)⁻¹ • GcL z := by rw [hmul, smul_smul, mul_right_comm, inv_mul_cancel₀ hnC, one_mul]
  refine ⟨⟨⟨⟨f, by simpa using h_eq (x := 1) (z := 1) one_ne_zero (by simp)⟩, fun a b ↦ by
    dsimp only; rw [h_eq (mul_ne_zero (hn a) (hn b)) (show ((y a * y b : 𝓞 E) : E) = _ by
      change (y a : E) * (y b : E) = _; rw [hy a, hy b]; push_cast; ring),
      map_mul, mul_smul_comm, smul_mul_assoc, smul_smul, Int.cast_mul, mul_inv, mul_comm (n a : ℂ)⁻¹]⟩,
    by simpa using h_eq (x := 0) (z := 0) one_ne_zero (by simp), fun a b ↦ by
    have hna : (n a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (hn a); have hnb : (n b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (hn b)
    dsimp only; rw [h_eq (mul_ne_zero (hn a) (hn b)) (show (((n b : 𝓞 E) * y a + (n a : 𝓞 E) * y b : 𝓞 E) : E) = _ by
      change (n b : E) * (y a : E) + (n a : E) * (y b : E) = _; rw [hy a, hy b]; push_cast; ring)]
    simp only [f, map_add, map_mul, hint, smul_mul_assoc, one_mul, smul_add, Int.cast_mul, mul_inv, mul_smul]
    congr 1 <;> [rw [inv_smul_smul₀ hnb]; rw [smul_comm (n b : ℂ)⁻¹, inv_smul_smul₀ hna]]⟩,
    fun c ↦ by simpa [GcL] using h_eq (x := (c : E)) (z := c) one_ne_zero (by simp)⟩

private lemma cmEmbAt_place {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (τ : InfinitePlace F) :
    InfinitePlace.mk ((cmEmbAt F d τ).comp (algebraMap F (cmCompositum F d))) = τ ∧
    InfinitePlace.mk (((starRingEnd ℂ).comp (cmEmbAt F d τ)).comp (algebraMap F (cmCompositum F d))) = τ := by
  have h1 : (cmEmbAt F d τ).comp (algebraMap F (cmCompositum F d)) = τ.embedding := by
    ext x; simp [(cmEmbAt_spec (F := F) d τ).1, Lib.HilbertModularForms.realEmb, InfinitePlace.embedding_of_isReal_apply]
  have h2 : ((starRingEnd ℂ).comp (cmEmbAt F d τ)).comp (algebraMap F (cmCompositum F d)) = τ.embedding := by
    ext x; rw [RingHom.comp_apply, RingHom.comp_apply, (cmEmbAt_spec (F := F) d τ).1, Lib.HilbertModularForms.realEmb,
      InfinitePlace.embedding_of_isReal_apply]
    exact RingHom.congr_fun (NumberField.IsTotallyReal.complexEmbedding_isReal τ.embedding) x
  exact ⟨by rw [h1, InfinitePlace.mk_embedding], by rw [h2, InfinitePlace.mk_embedding]⟩

private lemma cmEmbAt_ne_conj {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (τ₁ τ₂ : InfinitePlace F) :
    cmEmbAt F d τ₁ ≠ (starRingEnd ℂ).comp (cmEmbAt F d τ₂) := fun h ↦ by
  have him := congrArg (fun f : cmCompositum F d →+* ℂ ↦ (f (sqrtNegDGen F d)).im) h
  have hd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by have := Fact.out (p := d % 4 = 3); omega))
  simp [(cmEmbAt_spec (F := F) d τ₁).2.1, (cmEmbAt_spec (F := F) d τ₂).2.1] at him; linarith

private lemma cmEmbAt_ne_pair (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {τ τ₀ : InfinitePlace F} (hτ : τ ≠ τ₀) :
    cmEmbAt F d τ ≠ cmEmbAt F d τ₀ ∧ (starRingEnd ℂ).comp (cmEmbAt F d τ) ≠ (starRingEnd ℂ).comp (cmEmbAt F d τ₀) :=
  ⟨fun h ↦ hτ <| by have h' := congrArg (fun f : cmCompositum F d →+* ℂ ↦ InfinitePlace.mk (f.comp (algebraMap F _))) h; rwa [(cmEmbAt_place τ).1, (cmEmbAt_place τ₀).1] at h',
   fun h ↦ hτ <| by have h' := congrArg (fun f : cmCompositum F d →+* ℂ ↦ InfinitePlace.mk (f.comp (algebraMap F _))) h; rwa [(cmEmbAt_place τ).2, (cmEmbAt_place τ₀).2] at h'⟩

private lemma cmEmb_classification {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (σ : cmCompositum F d →+* ℂ) : let τ := InfinitePlace.mk (σ.comp (algebraMap F (cmCompositum F d)))
    σ = cmEmbAt F d τ ∨ σ = (starRingEnd ℂ).comp (cmEmbAt F d τ) := by
  intro τ
  have cm_ext (σ₁ σ₂ : cmCompositum F d →+* ℂ) (hF : σ₁.comp (algebraMap F _) = σ₂.comp (algebraMap F _))
      (hgen : σ₁ (sqrtNegDGen F d) = σ₂ (sqrtNegDGen F d)) : σ₁ = σ₂ := by
    let S : IntermediateField F New.Ω :=
      { carrier := {x | ∃ hx : x ∈ cmCompositum F d, σ₁ ⟨x, hx⟩ = σ₂ ⟨x, hx⟩}
        mul_mem' := fun ⟨hx, h1⟩ ⟨hy, h2⟩ ↦ ⟨(cmCompositum F d).mul_mem hx hy, by change σ₁ (⟨_, hx⟩ * ⟨_, hy⟩) = σ₂ (⟨_, hx⟩ * ⟨_, hy⟩); rw [map_mul, map_mul, h1, h2]⟩
        add_mem' := fun ⟨hx, h1⟩ ⟨hy, h2⟩ ↦ ⟨(cmCompositum F d).add_mem hx hy, by change σ₁ (⟨_, hx⟩ + ⟨_, hy⟩) = σ₂ (⟨_, hx⟩ + ⟨_, hy⟩); rw [map_add, map_add, h1, h2]⟩
        algebraMap_mem' := fun r ↦ ⟨(cmCompositum F d).algebraMap_mem r, RingHom.congr_fun hF r⟩
        inv_mem' := fun x ⟨hx, h1⟩ ↦ ⟨(cmCompositum F d).inv_mem hx, by
          show σ₁ ⟨x⁻¹, (cmCompositum F d).inv_mem hx⟩ = σ₂ ⟨x⁻¹, (cmCompositum F d).inv_mem hx⟩
          rw [show (⟨x⁻¹, _⟩ : cmCompositum F d) = ⟨x, hx⟩⁻¹ from rfl, map_inv₀, map_inv₀, h1]⟩ }
    ext x; exact ((IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (show sqrtNegDOmega d ∈ S from ⟨(sqrtNegDGen F d).2, hgen⟩))) x.2).2
  have hF : σ.comp (algebraMap F (cmCompositum F d)) = (cmEmbAt F d τ).comp (algebraMap F (cmCompositum F d)) := by
    ext x; have hreal := InfinitePlace.embedding_mk_eq_of_isReal (NumberField.IsTotallyReal.complexEmbedding_isReal (σ.comp (algebraMap F _)))
    simpa [Lib.HilbertModularForms.realEmb, InfinitePlace.embedding_of_isReal_apply, τ, (cmEmbAt_spec (F := F) d τ).1 x] using congrArg (fun f : F →+* ℂ ↦ f x) hreal.symm
  have hmul : (σ (sqrtNegDGen F d) - Complex.I * Real.sqrt d) * (σ (sqrtNegDGen F d) + Complex.I * Real.sqrt d) = 0 := by
    have hsq : (σ (sqrtNegDGen F d)) ^ 2 = -(d : ℂ) := by rw [← map_pow, sqrtNegDGen_sq, map_neg, map_natCast]
    have hd : ((Real.sqrt d : ℂ)) ^ 2 = (d : ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg d)
    calc _ = (σ (sqrtNegDGen F d)) ^ 2 - (Complex.I ^ 2) * ((Real.sqrt d : ℂ) ^ 2) := by ring
      _ = 0 := by rw [hsq, hd, Complex.I_sq]; ring
  have hspec_rt := (cmEmbAt_spec (F := F) d τ).2.1
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact Or.inl (cm_ext σ (cmEmbAt F d τ) hF ((sub_eq_zero.mp h1).trans hspec_rt.symm))
  · exact Or.inr (cm_ext σ ((starRingEnd ℂ).comp (cmEmbAt F d τ))
      (by ext x; simp [RingHom.comp_apply, RingHom.congr_fun hF x, (cmEmbAt_spec d τ).1]) (by simp [eq_neg_of_add_eq_zero_left h2, hspec_rt]))
private lemma cm_trace_eq_sum_sig (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (z₀ : UpperHalfPlane) (c : 𝓞 (cmCompositum F d)) :
    let m₀ : (cmCompositum F d →+* ℂ) → ℕ := fun σ ↦ open scoped Classical in if σ = cmEmbAt F d τ₀ then 2
      else if σ = (starRingEnd ℂ).comp (cmEmbAt F d τ₀) then 2 else if ∃ τ ≠ τ₀, σ = (starRingEnd ℂ).comp (cmEmbAt F d τ) then 4 else 0
    LinearMap.trace ℂ (carayolTangentSpace F) (carayolCMActionLin τ₀ d z₀ c) = ∑ σ : cmCompositum F d →+* ℂ, (m₀ σ : ℂ) * σ (c : cmCompositum F d) := by
  intro m₀; let eTan : carayolTangentSpace F ≃ₗ[ℂ] (InfinitePlace F × Fin 2 × Fin 2 → ℂ) :=
    { toFun := fun u p ↦ u p.1 p.2.1 p.2.2, invFun := fun f τ i j ↦ f (τ, i, j),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [show LinearMap.trace ℂ (carayolTangentSpace F) (carayolCMActionLin τ₀ d z₀ c) = LinearMap.trace ℂ (InfinitePlace F × Fin 2 × Fin 2 → ℂ)
      (eTan.toLinearMap.comp ((carayolCMActionLin τ₀ d z₀ c).comp eTan.symm.toLinearMap)) from by rw [← LinearMap.trace_conj' _ eTan]; rfl,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _)]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, LinearMap.comp_apply, LinearEquiv.coe_coe, Fintype.sum_prod_type]
  have hterm (τ : InfinitePlace F) : (∑ i : Fin 2, ∑ j : Fin 2, eTan (carayolCMActionLin τ₀ d z₀ c (eTan.symm (Pi.single (τ, i, j) 1))) (τ, i, j)) =
      open scoped Classical in if τ = τ₀ then 2 * cmEmbAt F d τ₀ (c : cmCompositum F d) + 2 * star (cmEmbAt F d τ₀ (c : cmCompositum F d)) else 4 * star (cmEmbAt F d τ (c : cmCompositum F d)) := by
    have ha (i j : Fin 2) : eTan (carayolCMActionLin τ₀ d z₀ c (eTan.symm (Pi.single (τ, i, j) 1))) (τ, i, j) =
        open scoped Classical in if τ = τ₀ then (if j = 0 then cmEmbAt F d τ₀ (c : cmCompositum F d) else star (cmEmbAt F d τ₀ (c : cmCompositum F d))) else star (cmEmbAt F d τ (c : cmCompositum F d)) := by
      change carayolCMActionFun τ₀ (fun _ ↦ -1) d z₀ c (eTan.symm (Pi.single (τ, i, j) 1)) τ i j = _; rw [carayolCMActionFun_apply_eq]; simp [eTan]
    simp_rw [ha]; open scoped Classical in by_cases hτ : τ = τ₀ <;> simp [hτ, Fin.sum_univ_two]; ring
  simp_rw [hterm]
  let toEmb : InfinitePlace F × Bool → (cmCompositum F d →+* ℂ) := fun p ↦ if p.2 then (starRingEnd ℂ).comp (cmEmbAt F d p.1) else cmEmbAt F d p.1
  have hbij : Function.Bijective toEmb := ⟨fun ⟨τ₁, b₁⟩ ⟨τ₂, b₂⟩ h ↦ by
      have hmk : τ₁ = τ₂ := by have h' := congrArg (fun f : cmCompositum F d →+* ℂ ↦ InfinitePlace.mk (f.comp (algebraMap F _))) h; cases b₁ <;> cases b₂ <;> simpa [toEmb, (cmEmbAt_place _).1, (cmEmbAt_place _).2] using h'
      subst hmk; cases b₁ <;> cases b₂ <;> try rfl
      · exact False.elim (cmEmbAt_ne_conj τ₁ τ₁ h)
      · exact False.elim (cmEmbAt_ne_conj τ₁ τ₁ h.symm),
    fun σ ↦ by rcases cmEmb_classification σ with h | h; exact ⟨(_, false), h.symm⟩; exact ⟨(_, true), h.symm⟩⟩
  rw [← Fintype.sum_bijective toEmb hbij (fun p ↦ (m₀ (toEmb p) : ℂ) * toEmb p (c : cmCompositum F d)) _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_; open scoped Classical in by_cases hτ : τ = τ₀
  · subst hτ; simp [toEmb, m₀, (cmEmbAt_ne_conj (F := F) τ τ).symm]; ring
  · obtain ⟨hne1, hne2⟩ := cmEmbAt_ne_pair d hτ
    have hmF : m₀ (cmEmbAt F d τ) = 0 := by simp [m₀, hne1, cmEmbAt_ne_conj (F := F) τ τ₀, show ¬∃ τ' ≠ τ₀, cmEmbAt F d τ = (starRingEnd ℂ).comp (cmEmbAt F d τ') from fun ⟨τ', _, h⟩ ↦ cmEmbAt_ne_conj τ τ' h]
    have hmT : m₀ ((starRingEnd ℂ).comp (cmEmbAt F d τ)) = 4 := by simp [m₀, (cmEmbAt_ne_conj (F := F) τ₀ τ).symm, hne2, show ∃ τ' ≠ τ₀, (starRingEnd ℂ).comp (cmEmbAt F d τ) = (starRingEnd ℂ).comp (cmEmbAt F d τ') from ⟨τ, hτ, rfl⟩]
    simp [toEmb, hτ, hmF, hmT]

/-- Exact `(2, 2)` at `τ₀` and `(0, 4)` at `τ ≠ τ₀` `E_d`-signature deduced from the trace
identity on `𝓞 E_d`. -/
theorem carayol_complex_fibre_signature (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {V : Type} [FinComplexSpace V]
    (Gc : 𝓞 (cmCompositum F d) →+* (V →L[ℂ] V)) (z₀ : UpperHalfPlane)
    (htrace : ∀ c : 𝓞 (cmCompositum F d), LinearMap.trace ℂ V (Gc c).toLinearMap =
        LinearMap.trace ℂ (carayolTangentSpace F) (carayolCMActionLin τ₀ d z₀ c)) :
    (⨆ σ : cmCompositum F d →+* ℂ, carayolEigenspace Gc σ) = ⊤ ∧ iSupIndep (carayolEigenspace Gc) ∧
    (∀ τ : InfinitePlace F,
      (τ = τ₀ → Module.finrank ℂ (carayolEigenspace Gc (cmEmbAt F d τ)) = 2 ∧
        Module.finrank ℂ (carayolEigenspace Gc ((starRingEnd ℂ).comp (cmEmbAt F d τ))) = 2) ∧
      (τ ≠ τ₀ → Module.finrank ℂ (carayolEigenspace Gc (cmEmbAt F d τ)) = 0 ∧
        Module.finrank ℂ (carayolEigenspace Gc ((starRingEnd ℂ).comp (cmEmbAt F d τ))) = 4)) := by
  let E := cmCompositum F d; obtain ⟨GcE, hGcE⟩ := extend_ringHom_to_field Gc
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ E
  let eE : AdjoinRoot (minpoly ℚ α) ≃ₐ[ℚ] E := (IntermediateField.adjoinRootEquivAdjoin ℚ
    (Algebra.IsIntegral.isIntegral α)).trans ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)
  have heE_root : eE (AdjoinRoot.root (minpoly ℚ α)) = α := by simp [eE, IntermediateField.adjoinRootEquivAdjoin_apply_root]
  let T : V →ₗ[ℂ] V := GcE α; let P : ℚ[X] := minpoly ℚ α
  have hcomp : GcE.comp (algebraMap ℚ E) = (algebraMap ℂ (V →ₗ[ℂ] V)).comp (algebraMap ℚ ℂ) := by
    ext q v
    have hq_rat : ((q.den : ℕ) : ℚ) * q = (q.num : ℤ) := by nth_rw 2 [← Rat.num_div_den q]; rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)]
    have h1 := congrArg (fun f : V →ₗ[ℂ] V ↦ f v) (congrArg GcE (show ((q.den : ℕ) : E) * (q : E) = ((q.num : ℤ) : E) from by exact_mod_cast hq_rat))
    have hdn : GcE ((q.den : ℕ) : E) = (q.den : ℂ) • 1 := by rw [map_natCast GcE q.den]; ext w; exact (Nat.cast_smul_eq_nsmul ℂ q.den w).symm
    have hnm : GcE ((q.num : ℤ) : E) = (q.num : ℂ) • 1 := by rw [map_intCast GcE q.num]; ext w; exact (Int.cast_smul_eq_zsmul ℂ q.num w).symm
    simp only [map_mul, mul_apply_eq_comp, hdn, hnm, LinearMap.smul_apply] at h1
    change (q.den : ℂ) • GcE (q : E) v = (q.num : ℂ) • v at h1
    have hdn0 : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz; change GcE (q : E) v = (q : ℂ) • v
    rw [← inv_smul_smul₀ hdn0 (GcE (q : E) v), h1, ← show ((q.den : ℕ) : ℂ) * (q : ℂ) = ((q.num : ℤ) : ℂ) from by exact_mod_cast hq_rat, ← smul_smul, inv_smul_smul₀ hdn0]
  have hT_ss : Module.End.IsSemisimple T := Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    ((Polynomial.Separable.map (f := algebraMap ℚ ℂ) (Algebra.IsSeparable.isSeparable ℚ α)).squarefree) <| by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hcomp, ← Polynomial.hom_eval₂ P (algebraMap ℚ E) GcE α, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  obtain ⟨nα, hnα, α₀, hα₀⟩ := exists_int_mul_mem_OE α
  have h_aeval (μ : ℂ) {v : V} (hv : T v = μ • v) (R : ℚ[X]) : GcE (Polynomial.aeval α R) v = Polynomial.eval₂ (algebraMap ℚ ℂ) μ R • v := by
    have hTn : ∀ k : ℕ, (T ^ k) v = (μ ^ k) • v := fun k ↦ by induction k with | zero => simp | succ k ih => rw [pow_succ, mul_apply_eq_comp, hv, map_smul, ih, smul_smul, mul_comm μ, ← pow_succ]
    have hq (r : ℚ) : GcE (algebraMap ℚ E r) = (algebraMap ℚ ℂ r) • 1 := by rw [← RingHom.comp_apply, hcomp, RingHom.comp_apply]; ext w; simp
    induction R using Polynomial.induction_on' with
    | add p q hp hq' => simp only [map_add, LinearMap.add_apply, Polynomial.eval₂_add, add_smul, hp, hq']
    | monomial n a => rw [Polynomial.aeval_monomial, map_mul, map_pow, mul_apply_eq_comp, hTn n, map_smul, hq a, LinearMap.smul_apply, show ((1 : V →ₗ[ℂ] V) v) = v from rfl, smul_smul, Polynomial.eval₂_monomial, mul_comm (μ ^ n)]
  have h_mk (Q : ℚ[X]) : eE (AdjoinRoot.mk (minpoly ℚ α) Q) = Polynomial.aeval α Q := by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul, map_pow]
      rw [show AdjoinRoot.of (minpoly ℚ α) a = algebraMap ℚ _ a from rfl, eE.commutes, heE_root, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  have h_gen (x : E) : ∃ Q : ℚ[X], x = Polynomial.aeval α Q := by
    obtain ⟨Q, hQ⟩ := AdjoinRoot.mk_surjective (eE.symm x); exact ⟨Q, by rw [← eE.apply_symm_apply x, ← hQ, h_mk Q]⟩
  have hσ_eval (σ : E →+* ℂ) (Q : ℚ[X]) : σ (Polynomial.aeval α Q) = Polynomial.eval₂ (algebraMap ℚ ℂ) (σ α) Q := by
    have hσQ : σ.comp (algebraMap ℚ E) = algebraMap ℚ ℂ := by ext r; simp
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂ Q (algebraMap ℚ E) σ α, hσQ]
  have heig_eq (σ : E →+* ℂ) : Module.End.eigenspace T (σ α) = carayolEigenspace Gc σ := by
    refine le_antisymm (le_iInf fun c v hv ↦ ?_) fun v hv ↦ ?_
    · rw [Module.End.mem_eigenspace_iff] at hv ⊢; obtain ⟨Q, hQ⟩ := h_gen (c : E); rw [← hGcE c, hQ, h_aeval (σ α) hv Q, hσ_eval σ Q]
    · rw [Module.End.mem_eigenspace_iff]
      have hαv := Module.End.mem_eigenspace_iff.mp ((iInf_le (fun c' ↦ Module.End.eigenspace (Gc c').toLinearMap (σ (c' : E))) α₀) hv)
      rw [← hGcE α₀, hα₀, map_mul, map_mul, map_intCast, map_intCast, mul_apply_eq_comp] at hαv
      have h_zsmul (w : V) : ((nα : V →ₗ[ℂ] V) w) = (nα : ℂ) • w := (Int.cast_smul_eq_zsmul ℂ nα w).symm
      have hn0 : (nα : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hnα; rw [h_zsmul, ← smul_smul] at hαv; rw [← inv_smul_smul₀ hn0 (T v), show T v = GcE α v from rfl, hαv, inv_smul_smul₀ hn0]
  have h_top : (⨆ σ : E →+* ℂ, carayolEigenspace Gc σ) = ⊤ := top_le_iff.mp <| hT_ss.iSup_eigenspace_eq_top.symm.trans_le <| iSup_le fun μ ↦ by
    by_cases hbot : Module.End.eigenspace T μ = ⊥
    · simp [hbot]
    · obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hμ_ev : Polynomial.eval₂ (algebraMap ℚ ℂ) μ P = 0 := (smul_eq_zero.mp <| by
        rw [← h_aeval μ (Module.End.mem_eigenspace_iff.mp hv_mem) P, minpoly.aeval ℚ α, map_zero, LinearMap.zero_apply]).resolve_right hv_ne
      let σ : E →+* ℂ := ((AdjoinRoot.liftAlgHom P (Algebra.ofId ℚ ℂ) μ hμ_ev).comp eE.symm.toAlgHom).toRingHom
      have hσα : σ α = μ := by change AdjoinRoot.liftAlgHom P (Algebra.ofId ℚ ℂ) μ hμ_ev (eE.symm α) = μ; rw [eE.symm_apply_eq.mpr heE_root.symm]; exact AdjoinRoot.liftAlgHom_root _ _ _ _
      exact le_iSup_of_le σ (by rw [← heig_eq σ, hσα])
  have h_indep : iSupIndep (carayolEigenspace Gc) := by
    have hinj : Function.Injective (fun σ : E →+* ℂ ↦ σ α) := fun σ₁ σ₂ h ↦ by ext x; obtain ⟨Q, rfl⟩ := h_gen x; simp [hσ_eval, h]
    rw [← show (Module.End.eigenspace T ∘ fun σ : E →+* ℂ ↦ σ α) = carayolEigenspace Gc from funext heig_eq]
    exact (Module.End.eigenspaces_iSupIndep T).comp hinj
  open Classical in
  let B := (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h_indep h_top).collectedBasis (fun σ ↦ Module.finBasis ℂ (carayolEigenspace Gc σ))
  have htr_Gc (c : 𝓞 E) : LinearMap.trace ℂ V (Gc c).toLinearMap = ∑ σ : E →+* ℂ, (Module.finrank ℂ (carayolEigenspace Gc σ) : ℂ) * σ (c : E) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ B]; simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hdiag (k : Fin (Module.finrank ℂ (carayolEigenspace Gc σ))) : B.repr ((Gc c).toLinearMap (B ⟨σ, k⟩)) ⟨σ, k⟩ = σ (c : E) := by
      have hmem : B ⟨σ, k⟩ ∈ carayolEigenspace Gc σ := by simp [B, DirectSum.IsInternal.collectedBasis_coe]
      rw [Module.End.mem_eigenspace_iff.mp ((iInf_le (fun c' ↦ Module.End.eigenspace (Gc c').toLinearMap (σ (c' : E))) c) hmem), map_smul, Finsupp.smul_apply, B.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    trans ∑ _ : Fin (Module.finrank ℂ (carayolEigenspace Gc σ)), σ (c : E)
    · exact Finset.sum_congr rfl fun k _ ↦ hdiag k
    · simp
  let m₀ (σ : E →+* ℂ) : ℕ := open scoped Classical in if σ = cmEmbAt F d τ₀ then 2
    else if σ = (starRingEnd ℂ).comp (cmEmbAt F d τ₀) then 2 else if ∃ τ ≠ τ₀, σ = (starRingEnd ℂ).comp (cmEmbAt F d τ) then 4 else 0
  have hcoeff (σ : E →+* ℂ) : (Module.finrank ℂ (carayolEigenspace Gc σ) : ℂ) = m₀ σ := by
    have hsum_zero (x : E) : ∑ σ : E →+* ℂ, ((Module.finrank ℂ (carayolEigenspace Gc σ) : ℂ) - (m₀ σ : ℂ)) * σ x = 0 := by
      obtain ⟨n, hn, c, hc⟩ := exists_int_mul_mem_OE x
      have h1 : ∑ σ : E →+* ℂ, (Module.finrank ℂ (carayolEigenspace Gc σ) : ℂ) * σ (c : E) = ∑ σ : E →+* ℂ, (m₀ σ : ℂ) * σ (c : E) := by rw [← htr_Gc c, htrace c, cm_trace_eq_sum_sig τ₀ d z₀ c]
      have hce : (n : ℂ) * ∑ σ : E →+* ℂ, ((Module.finrank ℂ (carayolEigenspace Gc σ) : ℂ) - (m₀ σ : ℂ)) * σ x = 0 :=
        calc _ = ∑ σ : E →+* ℂ, ((Module.finrank ℂ (carayolEigenspace Gc σ) : ℂ) - (m₀ σ : ℂ)) * ((n : ℂ) * σ x) := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = ∑ σ : E →+* ℂ, (Module.finrank ℂ (carayolEigenspace Gc σ) : ℂ) * σ (c : E) - ∑ σ : E →+* ℂ, (m₀ σ : ℂ) * σ (c : E) := by simp only [sub_mul, Finset.sum_sub_distrib, hc, map_mul, map_intCast]
          _ = 0 := sub_eq_zero.mpr h1
      exact (mul_eq_zero.mp hce).resolve_left (Int.cast_ne_zero.mpr hn)
    exact sub_eq_zero.mp (linearIndependent_iff'.mp ((linearIndependent_monoidHom E ℂ).comp RingHom.toMonoidHom
      (fun _ _ h ↦ RingHom.ext fun z ↦ DFunLike.congr_fun h z)) Finset.univ _ (by ext x; simpa [smul_eq_mul] using hsum_zero x) σ (Finset.mem_univ _))
  refine ⟨h_top, h_indep, fun τ ↦ ⟨fun hτ ↦ ?_, fun hτ ↦ ?_⟩⟩
  · subst hτ; have h1 := hcoeff (cmEmbAt F d τ); have h2 := hcoeff ((starRingEnd ℂ).comp (cmEmbAt F d τ))
    simp only [m₀, ↓reduceIte, (cmEmbAt_ne_conj (F := F) τ τ).symm] at h1 h2; exact ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩
  · have h1 := hcoeff (cmEmbAt F d τ); have h2 := hcoeff ((starRingEnd ℂ).comp (cmEmbAt F d τ)); obtain ⟨hne1, hne2⟩ := cmEmbAt_ne_pair d hτ
    simp only [m₀, hne1, hne2, cmEmbAt_ne_conj (F := F) τ τ₀, (cmEmbAt_ne_conj (F := F) τ₀ τ).symm, ↓reduceIte,
      show ¬∃ τ' ≠ τ₀, cmEmbAt F d τ = (starRingEnd ℂ).comp (cmEmbAt F d τ') from fun ⟨τ', _, h⟩ ↦ cmEmbAt_ne_conj τ τ' h,
      show ∃ τ' ≠ τ₀, (starRingEnd ℂ).comp (cmEmbAt F d τ) = (starRingEnd ℂ).comp (cmEmbAt F d τ') from ⟨τ, hτ, rfl⟩] at h1 h2
    exact ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩
end SignatureDeduction
end Lib.HilbertGalois.Carayol
