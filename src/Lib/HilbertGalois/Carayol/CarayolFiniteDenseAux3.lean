module

public import Lib.HilbertGalois.Carayol.CarayolFiniteDenseAux1
import Lib.HilbertGalois.Carayol.CarayolFiniteDenseAux2
import Lib.HilbertGalois.Carayol.CarayolSelfDualLocalDuality
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic

/-!
# Concrete `A1-later` Assembly: Finite Generic Dense Family & Unconditional Flat Theta Closure

Combines `CarayolFiniteDenseAux1`/`Aux2`, `finite_doubleCoset_carayolSimil`, and
`exists_analytic_carayolThetaCoord` to produce the finite generic dense family `j : ι → C.κ`,
the flat theta closure `A → M → Spec R`, `Fcm`- and `carayolQuatActionFun`-equivariant dual-torsion
identifications `eT n`, and Gaussian-corrected joint analyticity along `ℍ × V`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Submodule UpperHalfPlane
open scoped NumberField ComplexOrder

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

lemma submoduleQuotient_mk_eq_quotientAddGroup_mk {G : Type*} [AddCommGroup G]
    (S : Submodule ℤ G) (y : G) :
    (Submodule.Quotient.mk (R := ℤ) y : G ⧸ S) = QuotientAddGroup.mk y := rfl

lemma carayol_left_mul_selfDual {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {α : (carayolAlg D (cmCompositum F d))ˣ}
    (hα_herm : carayolStar α.val = α.val) {Q : Finset ℕ} {b : ℕ → ℤ}
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    (r : carayolAlg D (cmCompositum F d)) (hr : r ∈ carayolOrder 𝒪 d)
    {u : carayolAdelicAlg D (cmCompositum F d)} (hu : u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b) :
    carayolDiagEmbE D (cmCompositum F d) r * u ∈ carayolSelfDualAdelicLat 𝒪 d α Q b := by
  by_contra hnot
  let ℳ := carayolSelfDualAdelicLat 𝒪 d α Q b
  have _ : ContinuousAdd (carayolAdelicAlg D (cmCompositum F d)) := quat_continuousAdd
  have _ : ContinuousMul (carayolAdelicAlg D (cmCompositum F d)) := ⟨continuous_carayolAdelicAlg_mul D (cmCompositum F d)⟩
  have hℳ_open := (isOpen_and_commensurable_carayolSelfDual 𝒪 d α Q b 1).1
  let V := (fun z : carayolAdelicAlg D (cmCompositum F d) ↦ carayolDiagEmbE D _ r * z) ⁻¹' (ℳ : Set _)ᶜ
  have hV : IsOpen V := (ℳ.isClosed_of_isOpen hℳ_open).isOpen_compl.preimage (continuous_const.mul continuous_id)
  obtain ⟨a, haℳ, haV⟩ := (denseRange_carayolDiagEmbE_mul' (F := F) (D := D) (E := cmCompositum F d) 1).exists_mem_open (hℳ_open.inter hV) ⟨u, hu, hnot⟩
  have hs := carayolSelfDualFrameLat_left_stable 𝒪 d hα_herm hα_unit 1 hr (haℳ : a ∈ carayolSelfDualFrameLat 𝒪 d α Q b 1)
  change carayolDiagEmbE D _ (r * a) * (1 : carayolAdelicUnits D _).val ∈ ℳ at hs
  rw [map_mul, mul_assoc] at hs; exact haV hs

lemma carayolAdelicPairing_left_mul {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (N₁ : ℕ) (q : carayolAlg D (cmCompositum F d)) (u w : carayolAdelicAlg D (cmCompositum F d)) :
    carayolAdelicPairing α u (N₁ • (carayolDiagEmbE D _ q * w)) = carayolAdelicPairing α (carayolDiagEmbE D _ (carayolInv α q) * u) (N₁ • w) := by
  let S := carayolDiagEmbE D (cmCompositum F d) (carayolSkewElem F D d); let αf := carayolDiagEmbE D (cmCompositum F d) α.val
  let qf := carayolDiagEmbE D (cmCompositum F d) q; let qdf := carayolDiagEmbE D (cmCompositum F d) (carayolInv α q)
  have hstar_ns (z : carayolAdelicAlg D (cmCompositum F d)) : carayolStarAdelic (N₁ • z) = N₁ • carayolStarAdelic z := by rcases z with ⟨_, _, _, _⟩; ext <;> simp [carayolStarAdelic, nsmul_eq_mul]
  have hq_star : carayolStarAdelic qf * αf = αf * qdf := by
    rw [carayolStarAdelic_diagEmbE, ← map_mul, ← map_mul]; congr 1; simp only [carayolInv, ← mul_assoc, show α.val * (α⁻¹ : _).val = 1 from by rw [← Units.val_mul, mul_inv_cancel, Units.val_one], one_mul]
  have h_in : u * S * carayolStarAdelic (N₁ • (qf * w)) * αf = (u * S * carayolStarAdelic (N₁ • w) * αf) * qdf := by
    rw [hstar_ns, hstar_ns, carayolStarAdelic_mul (cmCompositum_star_algebraMap F d)]; simp only [mul_smul_comm, smul_mul_assoc]; congr 1; simp only [mul_assoc, hq_star]
  change New.ψf (cmCompositum F d) (quatTrd _) = New.ψf (cmCompositum F d) (quatTrd _); rw [h_in, quatTrd_adelic_mul_comm]; simp only [S, αf, qdf, mul_assoc]

lemma carayolQuatActionFun_betaPeriodMap {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (f : CarayolSignedFrame d e₀) (z : UpperHalfPlane) (q a : carayolAlg D (cmCompositum F d)) : carayolQuatActionFun d e₀ z q (carayolBetaPeriodMap f z a) = carayolBetaPeriodMap f z (q * a) := by
  have hinv : carayolTangentInvMap τ₀ (fun _ ↦ -1) z (fun τ'' ↦ Matrix.of (carayolBetaPeriodMap f z a τ'')) = fun τ' ↦ carayolRealEmb F d e₀ a τ' * (carayolBetaRightMat f τ').val :=
    (carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z).1 _
  have hmul (τ' : InfinitePlace F) : carayolRealEmb F d e₀ q τ' * (carayolRealEmb F d e₀ a τ' * (carayolBetaRightMat f τ').val) = carayolRealEmb F d e₀ (q * a) τ' * (carayolBetaRightMat f τ').val := by
    rw [← mul_assoc]; congr 1; by_cases hτ : τ' = τ₀
    · subst hτ; simpa [carayolRealEmb] using ((splitQuatToMat_hom_and_trace d e₀).2.2.1 q a).symm
    · simpa [carayolRealEmb, hτ] using ((ramQuatToMat_hom_and_trace d (hindef.2 τ' hτ)).2.2.1 q a).symm
  ext τ i j; change carayolTangentMap τ₀ (fun _ ↦ -1) z _ τ i j = _; simp_rw [hinv, hmul]; rfl

lemma carayol_phase_compat {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (P_pel : CarayolPELDatum F D τ₀ (cmCompositum F d)) (Q : Finset ℕ) (b : ℕ → ℤ) (N₁ : ℕ)
    (fOf : carayolSimilAdelic D d → CarayolSignedFrame d e₀)
    (L_frame : CarayolSignedFrame d e₀ → Submodule ℤ (carayolAlg D (cmCompositum F d)))
    (K_frame : ∀ f, Submodule ℤ (L_frame f))
    (LOf : carayolSimilAdelic D d × UpperHalfPlane → Submodule ℤ (carayolTangentSpace F))
    (hL_full : ∀ n, New.IsFullRankLattice (LOf n))
    (B : ∀ n, New.ThetaTori.LatticeForm (LOf n))
    (Fcm : (carayolSimilAdelic D d × UpperHalfPlane) → 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
    (hact : ∀ n, New.ThetaTori.IsHermitianAction (LOf n) (B n) (Fcm n) (carayolHalfInt F d))
    (hriem : ∀ n a₁ a₂, (B n).riemannForm (carayolBetaPeriodMap (fOf n.1) n.2 a₁)
        (carayolBetaPeriodMap (fOf n.1) n.2 a₂) = (N₁ : ℝ) * (carayolBetaForm P_pel.α (fOf n.1).β.val a₁ a₂ : ℝ))
    (hDual_iff : ∀ n y, carayolBetaPeriodMap (fOf n.1) n.2 y ∈ (B n).dualLattice ↔ y ∈ L_frame (fOf n.1))
    (ψ : ∀ n, (L_frame (fOf n.1) ⧸ K_frame (fOf n.1)) ≃+ CarayolDualTorsion (B n))
    (hψ : ∀ n (y : L_frame (fOf n.1)) (hy : carayolBetaPeriodMap (fOf n.1) n.2 y.1 ∈ (B n).dualLattice),
        (ψ n).toEquiv.toFun (Submodule.Quotient.mk (R := ℤ) y) = QuotientAddGroup.mk ⟨carayolBetaPeriodMap (fOf n.1) n.2 y.1, hy⟩)
    (eDual : ∀ f : CarayolSignedFrame d e₀, (L_frame f ⧸ K_frame f) ≃+
        (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1 ⧸
          (carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b).comap (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1).subtype))
    (hDual_mem : ∀ f (y : L_frame f),
        carayolDiagEmbE D _ y.1 * f.x.val ∈ carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1)
    (hDual_spec : ∀ f (y : L_frame f),
        eDual f (Submodule.Quotient.mk (R := ℤ) y) = QuotientAddGroup.mk ⟨carayolDiagEmbE D _ y.1 * f.x.val, hDual_mem f y⟩)
    (J : Type) [AddCommGroup J]
    (eDual_1 : J ≃+ (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1 ⧸
        (carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b).comap (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1).subtype))
    {n₁ n₂ : carayolSimilAdelic D d × UpperHalfPlane} {x₁ y₁ : (B n₁).dualLattice} {x₂ y₂ : (B n₂).dualLattice}
    (hx : eDual_1.symm (eDual (fOf n₁.1) ((ψ n₁).symm (QuotientAddGroup.mk x₁))) =
        eDual_1.symm (eDual (fOf n₂.1) ((ψ n₂).symm (QuotientAddGroup.mk x₂))))
    (hy : eDual_1.symm (eDual (fOf n₁.1) ((ψ n₁).symm (QuotientAddGroup.mk y₁))) = eDual_1.symm (eDual (fOf n₂.1) ((ψ n₂).symm (QuotientAddGroup.mk y₂)))) :
    (B n₁).riemannPhase x₁ y₁ = 1 ↔ (B n₂).riemannPhase x₂ y₂ = 1 := by
  let ℳ := carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b
  obtain ⟨ax₁, hax₁⟩ := (ψ n₁).surjective (QuotientAddGroup.mk x₁); obtain ⟨ay₁, hay₁⟩ := (ψ n₁).surjective (QuotientAddGroup.mk y₁)
  obtain ⟨ax₂, hax₂⟩ := (ψ n₂).surjective (QuotientAddGroup.mk x₂); obtain ⟨ay₂, hay₂⟩ := (ψ n₂).surjective (QuotientAddGroup.mk y₂)
  induction ax₁ using Submodule.Quotient.induction_on with | H a₁ => induction ay₁ using Submodule.Quotient.induction_on with | H b₁ =>
  induction ax₂ using Submodule.Quotient.induction_on with | H a₂ => induction ay₂ using Submodule.Quotient.induction_on with | H b₂ =>
  have hax₁' : QuotientAddGroup.mk x₁ = QuotientAddGroup.mk ⟨carayolBetaPeriodMap (fOf n₁.1) n₁.2 a₁.1, (hDual_iff n₁ a₁.1).mpr a₁.2⟩ := hax₁.symm.trans (hψ n₁ a₁ _)
  have hay₁' : QuotientAddGroup.mk y₁ = QuotientAddGroup.mk ⟨carayolBetaPeriodMap (fOf n₁.1) n₁.2 b₁.1, (hDual_iff n₁ b₁.1).mpr b₁.2⟩ := hay₁.symm.trans (hψ n₁ b₁ _)
  have hax₂' : QuotientAddGroup.mk x₂ = QuotientAddGroup.mk ⟨carayolBetaPeriodMap (fOf n₂.1) n₂.2 a₂.1, (hDual_iff n₂ a₂.1).mpr a₂.2⟩ := hax₂.symm.trans (hψ n₂ a₂ _)
  have hay₂' : QuotientAddGroup.mk y₂ = QuotientAddGroup.mk ⟨carayolBetaPeriodMap (fOf n₂.1) n₂.2 b₂.1, (hDual_iff n₂ b₂.1).mpr b₂.2⟩ := hay₂.symm.trans (hψ n₂ b₂ _)
  have hdx : eDual (fOf n₁.1) (Submodule.Quotient.mk (R := ℤ) a₁) = eDual (fOf n₂.1) (Submodule.Quotient.mk (R := ℤ) a₂) :=
    eDual_1.symm.injective (by rw [← hax₁, ← hax₂, (ψ n₁).symm_apply_apply, (ψ n₂).symm_apply_apply] at hx; exact hx)
  have hdy : eDual (fOf n₁.1) (Submodule.Quotient.mk (R := ℤ) b₁) = eDual (fOf n₂.1) (Submodule.Quotient.mk (R := ℤ) b₂) :=
    eDual_1.symm.injective (by rw [← hay₁, ← hay₂, (ψ n₁).symm_apply_apply, (ψ n₂).symm_apply_apply] at hy; exact hy)
  have hdiff (c₁ : L_frame (fOf n₁.1)) (c₂ : L_frame (fOf n₂.1)) (hc : eDual (fOf n₁.1) (Submodule.Quotient.mk (R := ℤ) c₁) = eDual (fOf n₂.1) (Submodule.Quotient.mk (R := ℤ) c₂)) :
      carayolDiagEmbE D _ c₁.1 * (fOf n₁.1).x.val - carayolDiagEmbE D _ c₂.1 * (fOf n₂.1).x.val ∈ ℳ := by
    have hq : (QuotientAddGroup.mk ⟨carayolDiagEmbE D _ c₁.1 * (fOf n₁.1).x.val, hDual_mem (fOf n₁.1) c₁⟩ :
        ↥(carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1) ⧸ ℳ.comap (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1).subtype) =
        QuotientAddGroup.mk ⟨carayolDiagEmbE D _ c₂.1 * (fOf n₂.1).x.val, hDual_mem (fOf n₂.1) c₂⟩ := (hDual_spec (fOf n₁.1) c₁).symm.trans (hc.trans (hDual_spec (fOf n₂.1) c₂))
    have hd := ℳ.neg_mem ((QuotientAddGroup.leftRel_apply (s := ℳ.comap (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1).subtype)).mp (Quotient.exact hq))
    rw [map_add, map_neg] at hd; change -(-(carayolDiagEmbE D _ c₁.1 * (fOf n₁.1).x.val) + carayolDiagEmbE D _ c₂.1 * (fOf n₂.1).x.val) ∈ ℳ at hd
    rwa [neg_add_rev, neg_neg, add_comm, ← sub_eq_add_neg] at hd
  have h_pair_eq := carayolAdelicPairing_congr_mod 𝒪 d P_pel.α_herm (hDual_mem (fOf n₁.1) a₁) (hDual_mem (fOf n₂.1) a₂) (hDual_mem (fOf n₁.1) b₁) (hDual_mem (fOf n₂.1) b₂) (hdiff a₁ a₂ hdx) (hdiff b₁ b₂ hdy)
  have _ := hL_full n₁; have _ := hL_full n₂; have _ := (hact n₁).isAppellHumbert; have _ := New.isPosRiemann_of_re_pos (hact n₁).pos
  have _ := (hact n₂).isAppellHumbert; have _ := New.isPosRiemann_of_re_pos (hact n₂).pos
  obtain ⟨ew₁, hew₁, -⟩ := carayolWeilPairing_props (B := B n₁) (χ := (hact n₁).multiplier); obtain ⟨ew₂, hew₂, -⟩ := carayolWeilPairing_props (B := B n₂) (χ := (hact n₂).multiplier)
  have h_ph1 : (B n₁).riemannPhase x₁ y₁ = (B n₁).riemannPhase (carayolBetaPeriodMap (fOf n₁.1) n₁.2 a₁.1) (carayolBetaPeriodMap (fOf n₁.1) n₁.2 b₁.1) := by rw [← hew₁, hax₁', hay₁']; exact hew₁ ⟨_, (hDual_iff n₁ a₁.1).mpr a₁.2⟩ ⟨_, (hDual_iff n₁ b₁.1).mpr b₁.2⟩
  have h_ph2 : (B n₂).riemannPhase x₂ y₂ = (B n₂).riemannPhase (carayolBetaPeriodMap (fOf n₂.1) n₂.2 a₂.1) (carayolBetaPeriodMap (fOf n₂.1) n₂.2 b₂.1) := by rw [← hew₂, hax₂', hay₂']; exact hew₂ ⟨_, (hDual_iff n₂ a₂.1).mpr a₂.2⟩ ⟨_, (hDual_iff n₂ b₂.1).mpr b₂.2⟩
  have hcoe (z : Circle) : (z : ℂ) = 1 ↔ z = 1 := ⟨fun h ↦ Subtype.ext h, fun h ↦ h ▸ rfl⟩
  have hcast (q : ℚ) (m : ℤ) : ((N₁ : ℝ) * (q : ℝ) = (m : ℝ)) ↔ ((N₁ : ℚ) * q = m) := by rw [← Rat.cast_natCast N₁, ← Rat.cast_mul, ← Rat.cast_intCast m, Rat.cast_inj]
  rw [h_ph1, h_ph2, New.RealComplexForm.riemannPhase, New.RealComplexForm.riemannPhase]; simp_rw [hcoe, Real.fourierChar_eq_one_iff, hriem n₁, hriem n₂, hcast]
  exact (carayolAdelicPairing_frame_iff' P_pel.α (fOf n₁.1).isFrame N₁ a₁.1 b₁.1).symm.trans ((by rw [h_pair_eq] :
    carayolAdelicPairing P_pel.α (carayolDiagEmbE D _ a₁.1 * (fOf n₁.1).x.val) (N₁ • (carayolDiagEmbE D _ b₁.1 * (fOf n₁.1).x.val)) = 1 ↔
    carayolAdelicPairing P_pel.α (carayolDiagEmbE D _ a₂.1 * (fOf n₂.1).x.val) (N₁ • (carayolDiagEmbE D _ b₂.1 * (fOf n₂.1).x.val)) = 1).trans (carayolAdelicPairing_frame_iff' P_pel.α (fOf n₂.1).isFrame N₁ a₂.1 b₂.1))

lemma carayol_eT_quat_and_Fcm {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ} (P_pel : CarayolPELDatum F D τ₀ (cmCompositum F d)) {Q : Finset ℕ} {b : ℕ → ℤ}
    (hP_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧ carayolEvalAtE D _ w (carayolDiagEmbE D _ (P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    (N₁ : ℕ) (fOf : carayolSimilAdelic D d → CarayolSignedFrame d e₀) (L_frame : CarayolSignedFrame d e₀ → Submodule ℤ (carayolAlg D (cmCompositum F d)))
    (K_frame : ∀ f, Submodule ℤ (L_frame f)) (LOf : carayolSimilAdelic D d × UpperHalfPlane → Submodule ℤ (carayolTangentSpace F)) (B : ∀ n, New.ThetaTori.LatticeForm (LOf n))
    (Fcm : (carayolSimilAdelic D d × UpperHalfPlane) → 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
    (hFcm : ∀ n c u, Fcm n c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d n.2 c u) (hDual_iff : ∀ n y, carayolBetaPeriodMap (fOf n.1) n.2 y ∈ (B n).dualLattice ↔ y ∈ L_frame (fOf n.1))
    (hDual_surj : ∀ n, ∀ v ∈ (B n).dualLattice, ∃ y ∈ L_frame (fOf n.1), carayolBetaPeriodMap (fOf n.1) n.2 y = v)
    (eDual : ∀ f : CarayolSignedFrame d e₀, (L_frame f ⧸ K_frame f) ≃+ (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1 ⧸ (carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b).comap (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1).subtype))
    (hDual_mem : ∀ f (y : L_frame f), carayolDiagEmbE D _ y.1 * f.x.val ∈ carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1)
    (hDual_spec : ∀ f (y : L_frame f), eDual f (Submodule.Quotient.mk (R := ℤ) y) = QuotientAddGroup.mk ⟨carayolDiagEmbE D _ y.1 * f.x.val, hDual_mem f y⟩)
    (J : Type) [AddCommGroup J] (eDual_1 : J ≃+ (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1 ⧸ (carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b).comap (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1).subtype))
    (eT : ∀ n, CarayolDualTorsion (B n) ≃+ J) (heT_apply : ∀ n (y : L_frame (fOf n.1)) (hy : carayolBetaPeriodMap (fOf n.1) n.2 y.1 ∈ (B n).dualLattice),
        eT n (QuotientAddGroup.mk ⟨carayolBetaPeriodMap (fOf n.1) n.2 y.1, hy⟩) = eDual_1.symm (eDual (fOf n.1) (Submodule.Quotient.mk (R := ℤ) y))) :
    (∀ q : carayolAlg D (cmCompositum F d), q ∈ carayolOrder 𝒪 d → carayolInv P_pel.α q ∈ carayolOrder 𝒪 d → ∃ φ_q : J →+ J,
      ∀ n (x : (B n).dualLattice) (hx : carayolQuatActionFun d e₀ n.2 q x.1 ∈ (B n).dualLattice), eT n (QuotientAddGroup.mk ⟨carayolQuatActionFun d e₀ n.2 q x.1, hx⟩) = φ_q (eT n (QuotientAddGroup.mk x))) ∧
    (∀ c : 𝓞 (cmCompositum F d), ∃ φ_c : J →+ J, ∀ n (x : (B n).dualLattice) (hx : Fcm n c x.1 ∈ (B n).dualLattice), eT n (QuotientAddGroup.mk ⟨Fcm n c x.1, hx⟩) = φ_c (eT n (QuotientAddGroup.mk x))) := by
  have heT_quat (q : carayolAlg D (cmCompositum F d)) (hq : q ∈ carayolOrder 𝒪 d) (hq_inv : carayolInv P_pel.α q ∈ carayolOrder 𝒪 d) :
      ∃ φ_q : J →+ J, ∀ n (x : (B n).dualLattice) (hx : carayolQuatActionFun d e₀ n.2 q x.1 ∈ (B n).dualLattice), eT n (QuotientAddGroup.mk ⟨carayolQuatActionFun d e₀ n.2 q x.1, hx⟩) = φ_q (eT n (QuotientAddGroup.mk x)) := by
    have hq_ℳ₁ (w : carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1) : carayolDiagEmbE D _ q * w.1 ∈ carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1 := fun u hu ↦ by
      have hw := w.2 _ (carayol_left_mul_selfDual 𝒪 d P_pel.α_herm hP_unit _ hq_inv hu); rw [Nat.cast_one, one_zsmul] at hw ⊢; rwa [carayolAdelicPairing_left_mul]
    let f_q : carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1 →+ carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1 :=
      { toFun w := ⟨carayolDiagEmbE D _ q * w.1, hq_ℳ₁ w⟩, map_zero' := Subtype.ext (mul_zero _), map_add' w₁ w₂ := Subtype.ext (mul_add _ _ _) }
    have hq_sub : (carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b).comap (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1).subtype ≤
        ((carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b).comap (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1).subtype).comap f_q :=
      fun w hw ↦ AddSubgroup.mem_comap.mpr (carayol_left_mul_selfDual 𝒪 d P_pel.α_herm hP_unit q hq (AddSubgroup.mem_comap.mp hw))
    let ψ_q := QuotientAddGroup.map ((carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b).comap (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1).subtype)
      ((carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b).comap (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1).subtype) f_q hq_sub
    refine ⟨eDual_1.symm.toAddMonoidHom.comp (ψ_q.comp eDual_1.toAddMonoidHom), fun n x hx ↦ ?_⟩
    obtain ⟨y, hy, hy_eq⟩ := hDual_surj n x.1 x.2
    have hquat_per : carayolQuatActionFun d e₀ n.2 q x.1 = carayolBetaPeriodMap (fOf n.1) n.2 (q * y) := by rw [← hy_eq]; exact carayolQuatActionFun_betaPeriodMap hindef d (fOf n.1) n.2 q y
    have hqy : q * y ∈ L_frame (fOf n.1) := (hDual_iff n (q * y)).mp (hquat_per ▸ hx)
    have hx_mk : (QuotientAddGroup.mk x : CarayolDualTorsion (B n)) = QuotientAddGroup.mk ⟨carayolBetaPeriodMap (fOf n.1) n.2 y, (hDual_iff n y).mpr hy⟩ := congrArg QuotientAddGroup.mk (Subtype.ext hy_eq.symm)
    have hqx_mk : (QuotientAddGroup.mk ⟨carayolQuatActionFun d e₀ n.2 q x.1, hx⟩ : CarayolDualTorsion (B n)) =
        QuotientAddGroup.mk ⟨carayolBetaPeriodMap (fOf n.1) n.2 (q * y), (hDual_iff n (q * y)).mpr hqy⟩ := congrArg QuotientAddGroup.mk (Subtype.ext hquat_per)
    rw [hqx_mk, hx_mk, heT_apply n ⟨q * y, hqy⟩, heT_apply n ⟨y, hy⟩, hDual_spec (fOf n.1) ⟨q * y, hqy⟩, hDual_spec (fOf n.1) ⟨y, hy⟩]
    dsimp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_def]; rw [eDual_1.apply_symm_apply]; congr 1
    have hmap := QuotientAddGroup.map_mk ((carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b).comap (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1).subtype)
      ((carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b).comap (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1).subtype) f_q hq_sub ⟨carayolDiagEmbE D _ y * (fOf n.1).x.val, hDual_mem (fOf n.1) ⟨y, hy⟩⟩
    refine Eq.trans ?_ hmap.symm; apply congrArg QuotientAddGroup.mk (Subtype.ext _); change carayolDiagEmbE D _ (q * y) * (fOf n.1).x.val = carayolDiagEmbE D _ q * (carayolDiagEmbE D _ y * (fOf n.1).x.val); rw [map_mul, mul_assoc]
  refine ⟨heT_quat, fun c ↦ ?_⟩; let E := cmCompositum F d; let q_c : carayolAlg D E := ⟨(c : E), 0, 0, 0⟩
  have hq_c : q_c ∈ carayolOrder 𝒪 d := Subring.subset_closure (Or.inl ⟨c, rfl⟩)
  have hq_c_inv : carayolInv P_pel.α q_c ∈ carayolOrder 𝒪 d := by
    have hst : carayolStar q_c = ⟨((star c : 𝓞 E) : E), 0, 0, 0⟩ := QuaternionAlgebra.ext (New.coe_star_ringOfIntegers c).symm (by simp [q_c, carayolStar]) (by simp [q_c, carayolStar]) (by simp [q_c, carayolStar])
    have hcomm : (P_pel.α⁻¹ : _).val * carayolStar q_c * P_pel.α.val = carayolStar q_c := by
      rw [hst, show (P_pel.α⁻¹ : _).val * ⟨((star c : 𝓞 E) : E), 0, 0, 0⟩ = ⟨((star c : 𝓞 E) : E), 0, 0, 0⟩ * (P_pel.α⁻¹ : _).val from by
        rcases (P_pel.α⁻¹ : _).val with ⟨_, _, _, _⟩; ext <;> simp <;> ring, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    change (P_pel.α⁻¹ : _).val * carayolStar q_c * P_pel.α.val ∈ carayolOrder 𝒪 d; rw [hcomm, hst]; exact Subring.subset_closure (Or.inl ⟨star c, rfl⟩)
  obtain ⟨φ_c, hφ_c⟩ := heT_quat q_c hq_c hq_c_inv
  have hF_eq (n) (u : carayolTangentSpace F) : Fcm n c u = carayolQuatActionFun d e₀ n.2 q_c u := by
    rw [hFcm n c u]; ext τ i j
    have hcm (τ' : InfinitePlace F) : carayolRealEmb F d e₀ q_c τ' * carayolTangentInvMap τ₀ (fun _ ↦ -1) n.2 (fun τ'' ↦ Matrix.of (u τ'')) τ' =
        cmEmbAt F d τ' (c : E) • carayolTangentInvMap τ₀ (fun _ ↦ -1) n.2 (fun τ'' ↦ Matrix.of (u τ'')) τ' := by
      by_cases hτ : τ' = τ₀
      · subst hτ; ext a b; simp [carayolRealEmb, q_c, splitQuatToMat, smul_eq_mul]
      · ext a b; fin_cases a <;> fin_cases b <;> simp [carayolRealEmb, hτ, q_c, ramQuatToMat, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
    change carayolTangentMap τ₀ (fun _ ↦ -1) n.2 _ τ i j = carayolTangentMap τ₀ (fun _ ↦ -1) n.2 _ τ i j; simp_rw [hcm]
  refine ⟨φ_c, fun n x hx ↦ ?_⟩; have hx' : carayolQuatActionFun d e₀ n.2 q_c x.1 ∈ (B n).dualLattice := hF_eq n x.1 ▸ hx
  rw [show (⟨Fcm n c x.1, hx⟩ : (B n).dualLattice) = ⟨carayolQuatActionFun d e₀ n.2 q_c x.1, hx'⟩ from Subtype.ext (hF_eq n x.1)]; exact hφ_c n x hx'

lemma carayol_frame_quot_adelic_sub {D : QuatAlg F} {τ₀ : InfinitePlace F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ} (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    {f₁ f : CarayolSignedFrame d e₀} (hf₁ : f₁.x.val = 1) {L₁ L : Submodule ℤ (carayolAlg D (cmCompositum F d))} {ℳ_m : AddSubgroup (carayolAdelicAlg D (cmCompositum F d))}
    (e₁ : (L₁ ⧸ (carayolSelfDualFrameLat 𝒪 d α Q b f₁.x).comap L₁.subtype) ≃+ (ℳ_m ⧸ (carayolSelfDualAdelicLat 𝒪 d α Q b).comap ℳ_m.subtype))
    (e : (L ⧸ (carayolSelfDualFrameLat 𝒪 d α Q b f.x).comap L.subtype) ≃+ (ℳ_m ⧸ (carayolSelfDualAdelicLat 𝒪 d α Q b).comap ℳ_m.subtype))
    (h1_mem : ∀ y : L₁, carayolDiagEmbE D _ y.1 * f₁.x.val ∈ ℳ_m) (h1_spec : ∀ y : L₁, e₁ (QuotientAddGroup.mk y) = QuotientAddGroup.mk ⟨carayolDiagEmbE D _ y.1 * f₁.x.val, h1_mem y⟩)
    (h_mem : ∀ y : L, carayolDiagEmbE D _ y.1 * f.x.val ∈ ℳ_m) (h_spec : ∀ y : L, e (QuotientAddGroup.mk y) = QuotientAddGroup.mk ⟨carayolDiagEmbE D _ y.1 * f.x.val, h_mem y⟩)
    (a : L₁ ⧸ (carayolSelfDualFrameLat 𝒪 d α Q b f₁.x).comap L₁.subtype) :
    let x := (e.symm (e₁ a)).out; carayolDiagEmbE D _ x.1 * f.x.val - carayolDiagEmbE D _ a.out.1 ∈ carayolSelfDualAdelicLat 𝒪 d α Q b := by
  intro x; have h1 := h_spec x; have h2 : e (QuotientAddGroup.mk x) = e₁ a := by rw [← submoduleQuotient_mk_eq_quotientAddGroup_mk, Submodule.Quotient.mk_out]; exact e.apply_symm_apply _
  have h3 : e₁ a = QuotientAddGroup.mk ⟨carayolDiagEmbE D _ a.out.1 * f₁.x.val, h1_mem a.out⟩ := by conv_lhs => rw [← Submodule.Quotient.mk_out a, submoduleQuotient_mk_eq_quotientAddGroup_mk]; exact h1_spec a.out
  have hq : (QuotientAddGroup.mk ⟨carayolDiagEmbE D _ a.out.1 * f₁.x.val, h1_mem a.out⟩ : ↥ℳ_m ⧸ (carayolSelfDualAdelicLat 𝒪 d α Q b).comap ℳ_m.subtype) =
      QuotientAddGroup.mk ⟨carayolDiagEmbE D _ x.1 * f.x.val, h_mem x⟩ := (h1.symm.trans (h2.trans h3)).symm
  have hdiff := (QuotientAddGroup.leftRel_apply (s := (carayolSelfDualAdelicLat 𝒪 d α Q b).comap ℳ_m.subtype)).mp (Quotient.exact hq); rw [AddSubgroup.mem_comap, map_add, map_neg] at hdiff
  change -(carayolDiagEmbE D _ a.out.1 * f₁.x.val) + carayolDiagEmbE D _ x.1 * f.x.val ∈ carayolSelfDualAdelicLat 𝒪 d α Q b at hdiff; rwa [hf₁, mul_one, neg_add_eq_sub] at hdiff

lemma carayolBaseDualLat_r_pow_eq {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ) (N₁ r i_cut : ℕ) : carayolBaseDualLat 𝒪 d α Q b (r ^ i_cut * N₁) = carayolLevelLat 𝒪 d α Q b N₁ r i_cut := by
  ext z; refine forall₂_congr fun a ha ↦ exists_congr fun m ↦ ?_
  have hst : carayolStar (((r ^ i_cut : ℕ) : ℤ) • z) = ((r ^ i_cut : ℕ) : ℤ) • carayolStar z := by rcases z with ⟨_, _, _, _⟩; ext <;> simp [carayolStar]
  have hsm : carayolForm α (carayolTwistSkew F D d α) a (((r ^ i_cut : ℕ) : ℤ) • z) = ((r ^ i_cut : ℕ) : ℚ) * carayolForm α (carayolTwistSkew F D d α) a z := by
    change Algebra.trace ℚ _ (quatTrd (a * carayolTwistSkew F D d α * ((α⁻¹ : _).val * carayolStar (((r ^ i_cut : ℕ) : ℤ) • z) * α.val))) = _
    rw [hst, mul_smul_comm, smul_mul_assoc, mul_smul_comm, map_zsmul, map_zsmul, zsmul_eq_mul]; push_cast; rfl
  change _ ↔ _ * carayolForm α (carayolTwistSkew F D d α) a (((r ^ i_cut : ℕ) : ℤ) • z) = _; rw [hsm]; push_cast; ring_nf

lemma carayol_lagrangian_props {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {r : ℕ}
    (LOf : carayolSimilAdelic D d × UpperHalfPlane → Submodule ℤ (carayolTangentSpace F)) (hL_full : ∀ n, New.IsFullRankLattice (LOf n))
    (B₀ B : ∀ n, New.ThetaTori.LatticeForm (LOf n)) (hB_nsmul : ∀ n, B n = (r ^ 2) • B₀ n)
    (Fcm : (carayolSimilAdelic D d × UpperHalfPlane) → 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
    (hact₀ : ∀ n, New.ThetaTori.IsHermitianAction (LOf n) (B₀ n) (Fcm n) (carayolHalfInt F d)) (hact : ∀ n, New.ThetaTori.IsHermitianAction (LOf n) (B n) (Fcm n) (carayolHalfInt F d))
    (J : Type) [AddCommGroup J] [Finite J] (eT : ∀ n, CarayolDualTorsion (B n) ≃+ J) (n₀ : carayolSimilAdelic D d × UpperHalfPlane)
    (Λ₀ : AddSubgroup (CarayolDualTorsion (B n₀))) (hΛ₀_tor : ∀ x, r • x = 0 → x ∈ Λ₀)
    (hΛ₀_lag : ∀ x : (B n₀).dualLattice, QuotientAddGroup.mk x ∈ Λ₀ ↔ ∀ y : (B n₀).dualLattice, QuotientAddGroup.mk y ∈ Λ₀ → (B n₀).riemannPhase x y = 1)
    (Lg : AddSubgroup J) (hLg : Lg = Λ₀.map (eT n₀).toAddMonoidHom)
    (h_phase_compat : ∀ {n₁ n₂ : carayolSimilAdelic D d × UpperHalfPlane} {x₁ y₁ : (B n₁).dualLattice} {x₂ y₂ : (B n₂).dualLattice},
      eT n₁ (QuotientAddGroup.mk x₁) = eT n₂ (QuotientAddGroup.mk x₂) → eT n₁ (QuotientAddGroup.mk y₁) = eT n₂ (QuotientAddGroup.mk y₂) → ((B n₁).riemannPhase x₁ y₁ = 1 ↔ (B n₂).riemannPhase x₂ y₂ = 1)) :
    (∀ n (x : (B n).dualLattice), QuotientAddGroup.mk x ∈ Lg.comap (eT n).toAddMonoidHom ↔ ∀ y : (B n).dualLattice, QuotientAddGroup.mk y ∈ Lg.comap (eT n).toAddMonoidHom → (B n).riemannPhase x y = 1) ∧
    (∀ n, carayolRTorsionLattice (LOf n) r ≤ lagrangianLattice (B n) (Lg.comap (eT n).toAddMonoidHom)) ∧
    (∀ n, ∀ l ∈ lagrangianLattice (B n) (Lg.comap (eT n).toAddMonoidHom), Fcm n (carayolRescaledBeta (B n) (carayolHalfInt F d)) l ∈ lagrangianLattice (B n) (Lg.comap (eT n).toAddMonoidHom)) := by
  have hΛ_all (n) (x : (B n).dualLattice) : QuotientAddGroup.mk x ∈ Lg.comap (eT n).toAddMonoidHom ↔ ∀ y : (B n).dualLattice, QuotientAddGroup.mk y ∈ Lg.comap (eT n).toAddMonoidHom → (B n).riemannPhase x y = 1 := by
    have hmem (z : (B n).dualLattice) : QuotientAddGroup.mk z ∈ Lg.comap (eT n).toAddMonoidHom ↔ (eT n₀).symm (eT n (QuotientAddGroup.mk z)) ∈ Λ₀ := by
      simp [hLg, AddSubgroup.mem_map]; exact ⟨fun ⟨t, ht, h⟩ ↦ (by simpa [← h] using ht), fun h ↦ ⟨_, h, by simp⟩⟩
    rw [hmem x]; constructor
    · intro hx y hy; obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective ((eT n₀).symm (eT n (QuotientAddGroup.mk x))); obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective ((eT n₀).symm (eT n (QuotientAddGroup.mk y)))
      exact (h_phase_compat (eT n₀ |>.symm.injective (by simp [hx₀])) (eT n₀ |>.symm.injective (by simp [hy₀]))).mpr ((hΛ₀_lag x₀).mp (hx₀ ▸ hx) y₀ (hy₀ ▸ (hmem y).mp hy))
    · intro h; obtain ⟨x₀, hx₀⟩ := QuotientAddGroup.mk_surjective ((eT n₀).symm (eT n (QuotientAddGroup.mk x))); rw [← hx₀, hΛ₀_lag]; intro y₀ hy₀
      obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective ((eT n).symm (eT n₀ (QuotientAddGroup.mk y₀))); exact (h_phase_compat (eT n₀ |>.symm.injective (by simp [hx₀])) (by simp [hy])).mp (h y ((hmem y).mpr (by simp [hy, hy₀])))
  have hLr_all (n) : carayolRTorsionLattice (LOf n) r ≤ lagrangianLattice (B n) (Lg.comap (eT n).toAddMonoidHom) := fun x hx ↦ by
    have hx_dual : x ∈ (B n).dualLattice := fun l hl ↦ by
      obtain ⟨k, hk⟩ := (hact₀ n).riemannForm_integral (r • x) hx l hl; refine ⟨r * k, ?_⟩
      have ha : (B₀ n).riemannForm (r • x) l = (r : ℝ) * (B₀ n).riemannForm x l := by simp only [← Nat.cast_smul_eq_nsmul ℝ, map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hb' : (B n).riemannForm x l = (r : ℝ) ^ 2 * (B₀ n).riemannForm x l := by rw [hB_nsmul n, map_nsmul]; simp only [LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_pow]
      rw [hb', show (r * k : ℤ) = (r : ℝ) * k from by push_cast; rfl, ← hk, ha]; ring
    refine ⟨⟨x, hx_dual⟩, ?_, rfl⟩; change eT n (QuotientAddGroup.mk ⟨x, hx_dual⟩) ∈ Lg
    have hr0 : r • ((eT n₀).symm (eT n (QuotientAddGroup.mk ⟨x, hx_dual⟩))) = 0 := by
      rw [← map_nsmul (eT n₀).symm, ← map_nsmul (eT n), ← QuotientAddGroup.mk_nsmul, show (QuotientAddGroup.mk (r • (⟨x, hx_dual⟩ : (B n).dualLattice)) : CarayolDualTorsion (B n)) = 0 from by rw [QuotientAddGroup.eq_zero_iff]; exact hx, map_zero, map_zero]
    rw [hLg]; exact ⟨_, hΛ₀_tor _ hr0, by simp⟩
  have hβ_stab (n) : ∀ l ∈ lagrangianLattice (B n) (Lg.comap (eT n).toAddMonoidHom), Fcm n (carayolRescaledBeta (B n) (carayolHalfInt F d)) l ∈ lagrangianLattice (B n) (Lg.comap (eT n).toAddMonoidHom) := fun l hl ↦ by
    have _ := hL_full n; obtain ⟨h_le, -, h_self⟩ := lagrangianLattice_isFullRank_and_selfDual (hact n) (hΛ_all n)
    have h_card : Nat.card (CarayolDualTorsion (B n)) • l ∈ LOf n := by
      have _ := (hact n).isAppellHumbert; have _ := New.isPosRiemann_of_re_pos (hact n).pos; have _ : Finite (CarayolDualTorsion (B n)) := Finite.of_equiv _ (eT n).toEquiv.symm
      obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard (QuotientAddGroup.mk ⟨l, fun m hm ↦ (h_self.ge hl) m (h_le hm)⟩ : CarayolDualTorsion (B n))
      have h0 : Nat.card (CarayolDualTorsion (B n)) • (QuotientAddGroup.mk ⟨l, fun m hm ↦ (h_self.ge hl) m (h_le hm)⟩ : CarayolDualTorsion (B n)) = 0 := by rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
      rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
    rw [show Fcm n (carayolRescaledBeta (B n) (carayolHalfInt F d)) l = Fcm n (carayolHalfInt F d) (Nat.card (CarayolDualTorsion (B n)) • l) - (Nat.card (CarayolDualTorsion (B n)) / 2) • l by
      rw [carayolRescaledBeta, map_sub, map_nsmul, map_natCast, sub_apply, smul_apply, ← map_nsmul]; congr 1]
    exact Submodule.sub_mem _ (h_le ((hact n).map_mem _ _ h_card)) (nsmul_mem hl _)
  exact ⟨hΛ_all, hLr_all, hβ_stab⟩

lemma carayol_rank_sigma {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ} (P_pel : CarayolPELDatum F D τ₀ (cmCompositum F d))
    (hP_0 : (((-1 : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ P_pel.α.val)).PosDef) (hP_ram : ∀ τ : InfinitePlace F, τ ≠ τ₀ → ((-1 : ℂ) • ramQuatToMat F d τ P_pel.α.val).PosDef)
    {Q : Finset ℕ} {b : ℕ → ℤ} (hP_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧ carayolEvalAtE D _ w (carayolDiagEmbE D _ (P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {r N₀ : ℕ} (hr_pos : 0 < r) (hN₀_pos : 0 < N₀) (hN₀_pair : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b, ∀ v ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b, carayolAdelicPairing P_pel.α u (N₀ • v) = 1)
    (fOf : carayolSimilAdelic D d → CarayolSignedFrame d e₀) (LOf : carayolSimilAdelic D d × UpperHalfPlane → Submodule ℤ (carayolTangentSpace F))
    (hL_full : ∀ n, New.IsFullRankLattice (LOf n)) (hLOf : ∀ n, LOf n = carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf n.1) n.2)
    (B : ∀ n, New.ThetaTori.LatticeForm (LOf n)) (hB : ∀ n u v, B n u v = carayolHermitianPair d e₀ P_pel.α.val (fun _ ↦ -1) (r ^ 2 * N₀) n.2 u v)
    (Fcm : (carayolSimilAdelic D d × UpperHalfPlane) → 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
    (hact : ∀ n, New.ThetaTori.IsHermitianAction (LOf n) (B n) (Fcm n) (carayolHalfInt F d)) (hodd : ∀ n, Odd (Nat.card (CarayolDualTorsion (B n)))) (n : carayolSimilAdelic D d × UpperHalfPlane) (k : ℕ) :
    Module.finrank ℂ ((r ^ k • B n).thetaSpace ((carayolRescaledAction (hact n) (hodd n)).multiplier ^ r ^ k)) = carayolConcreteRanks 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r k := by
  let N₁ := r ^ 2 * N₀; let Nk := r ^ k * N₁; have hNk_pos : 0 < Nk := by positivity
  have hNk_pair : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b, ∀ v ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b, carayolAdelicPairing P_pel.α u (Nk • v) = 1 := fun u hu v hv ↦ by
    rw [show Nk • v = N₀ • ((r ^ k * r ^ 2) • v) from by rw [← mul_nsmul]; congr 1; simp only [Nk, N₁]; ring]; exact hN₀_pair u hu _ (AddSubgroup.nsmul_mem _ hv _)
  obtain ⟨Bk, -, hBk, -, -, ⟨eTk⟩⟩ := exists_carayolBeta_hermitianAction_and_dualEquiv hindef 𝒪 d P_pel hP_0 hP_ram hP_unit hNk_pos hNk_pair (fOf n.1) n.2
  let hk_act := (carayolRescaledAction (hact n) (hodd n)).nsmul (m := r ^ k) (pow_ne_zero k hr_pos.ne')
  have hk_mult : hk_act.multiplier = (carayolRescaledAction (hact n) (hodd n)).multiplier ^ r ^ k := by
    ext x; dsimp only [New.ThetaTori.IsHermitianAction.multiplier, New.ThetaTori.canonicalMultiplier, Pi.pow_apply]; rw [← Complex.exp_natCast_mul]; congr 1
    rw [show (r ^ k • B n).riemannForm _ x = (r ^ k : ℝ) * (B n).riemannForm _ x from by rw [map_nsmul, LinearMap.smul_apply, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_pow]]; push_cast; ring
  have _ := hL_full n; have _ := hk_act.isAppellHumbert; have _ := New.isPosRiemann_of_re_pos hk_act.pos; have hsq := hk_act.isAppellHumbert.finrank_thetaSpace_sq
  have h_form (u v : carayolTangentSpace F) : (r ^ k • B n).riemannForm u v = Bk.riemannForm u v := by
    have heq (a b : carayolTangentSpace F) : (r ^ k • B n) a b = Bk a b := by change r ^ k • B n a b = Bk a b; rw [nsmul_eq_mul, hB, hBk]; dsimp only [carayolHermitianPair, Nk, N₁]; rw [← mul_assoc]; congr 1; push_cast; ring
    change ((r ^ k • B n) u v - (r ^ k • B n) v u).im / (2 * Real.pi) = (Bk u v - Bk v u).im / (2 * Real.pi); rw [heq u v, heq v u]
  have h_dual_eq : ∀ x, x ∈ (r ^ k • B n).dualLattice ↔ x ∈ Bk.dualLattice := fun x ↦ by
    change (∀ l ∈ LOf n, ∃ m : ℤ, (r ^ k • B n).riemannForm x l = m) ↔ (∀ l ∈ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf n.1) n.2, ∃ m : ℤ, Bk.riemannForm x l = m)
    rw [hLOf n]; exact forall₂_congr fun l _ ↦ exists_congr fun m ↦ by rw [h_form]
  have h_idx : (LOf n).toAddSubgroup.relIndex (r ^ k • B n).dualLattice.toAddSubgroup = Nat.card (CarayolDualTorsion Bk) := by
    rw [AddSubgroup.relIndex, AddSubgroup.index]; refine Nat.card_congr ⟨Quotient.lift (fun x ↦ QuotientAddGroup.mk ⟨x.1, (h_dual_eq x.1).mp x.2⟩) fun x y h ↦ ?_,
      Quotient.lift (fun x ↦ QuotientAddGroup.mk ⟨x.1, (h_dual_eq x.1).mpr x.2⟩) fun x y h ↦ ?_, fun q ↦ Quotient.inductionOn q fun _ ↦ rfl, fun q ↦ Quotient.inductionOn q fun _ ↦ rfl⟩
    · rw [QuotientAddGroup.eq]; have h' : -(x.1) + y.1 ∈ LOf n := QuotientAddGroup.eq.mp (Quotient.sound h); change -(x.1) + y.1 ∈ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf n.1) n.2; rwa [← hLOf n]
    · rw [QuotientAddGroup.eq]; have h' : -(x.1) + y.1 ∈ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf n.1) n.2 := QuotientAddGroup.eq.mp (Quotient.sound h); change -(x.1) + y.1 ∈ LOf n; rwa [hLOf n]
  rw [hk_mult, h_idx, Nat.card_congr eTk.toEquiv] at hsq; dsimp only [carayolConcreteRanks]; rw [← hsq, Nat.sqrt_eq']

lemma carayol_hpt_dual_zero_cm {D : QuatAlg F} {τ₀ : InfinitePlace F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ} (P_pel : CarayolPELDatum F D τ₀ (cmCompositum F d)) {Q : Finset ℕ} {b : ℕ → ℤ}
    (hP_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) → carayolEvalAtE D _ w (carayolDiagEmbE D _ P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧ carayolEvalAtE D _ w (carayolDiagEmbE D _ (P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    (N₁ r i_cut : ℕ) (fOf : carayolSimilAdelic D d → CarayolSignedFrame d e₀) (L_frame : CarayolSignedFrame d e₀ → Submodule ℤ (carayolAlg D (cmCompositum F d)))
    (K_frame : ∀ f, Submodule ℤ (L_frame f)) (LOf : carayolSimilAdelic D d × UpperHalfPlane → Submodule ℤ (carayolTangentSpace F)) (B : ∀ n, New.ThetaTori.LatticeForm (LOf n))
    (Fcm : (carayolSimilAdelic D d × UpperHalfPlane) → 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
    (hDual_iff : ∀ n y, carayolBetaPeriodMap (fOf n.1) n.2 y ∈ (B n).dualLattice ↔ y ∈ L_frame (fOf n.1)) (hL_iff : ∀ n y, carayolBetaPeriodMap (fOf n.1) n.2 y ∈ LOf n ↔ y ∈ carayolSelfDualFrameLat 𝒪 d P_pel.α Q b (fOf n.1).x)
    (hΦ_sub : ∀ (n : carayolSimilAdelic D d × UpperHalfPlane) a₁ a₂, carayolBetaPeriodMap (fOf n.1) n.2 (a₁ - a₂) = carayolBetaPeriodMap (fOf n.1) n.2 a₁ - carayolBetaPeriodMap (fOf n.1) n.2 a₂)
    (hFcm_Φ : ∀ n c y, Fcm n c (carayolBetaPeriodMap (fOf n.1) n.2 y) = carayolBetaPeriodMap (fOf n.1) n.2 ((c : cmCompositum F d) • y))
    (eDual : ∀ f : CarayolSignedFrame d e₀, (L_frame f ⧸ K_frame f) ≃+ (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1 ⧸ (carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b).comap (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1).subtype))
    (eDual_1 : carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁ ≃+ (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1 ⧸ (carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b).comap (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1).subtype))
    (eT : ∀ n, CarayolDualTorsion (B n) ≃+ carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁)
    (heT_apply : ∀ n (y : L_frame (fOf n.1)) (hy : carayolBetaPeriodMap (fOf n.1) n.2 y.1 ∈ (B n).dualLattice), eT n (QuotientAddGroup.mk ⟨carayolBetaPeriodMap (fOf n.1) n.2 y.1, hy⟩) = eDual_1.symm (eDual (fOf n.1) (Submodule.Quotient.mk (R := ℤ) y)))
    (hMod : Module (𝓞 (cmCompositum F d)) (carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut))
    (hMod_spec : ∀ (c : 𝓞 (cmCompositum F d)) (y : carayolLevelLat 𝒪 d P_pel.α Q b N₁ r i_cut), hMod.smul c (QuotientAddGroup.mk y : carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut) = (QuotientAddGroup.mk (⟨(c : cmCompositum F d) • y.1,
        (carayolLevelQuot_smul_mem 𝒪 d P_pel.α_herm hP_unit N₁ r i_cut c).1 y.1 y.2⟩ : carayolLevelLat 𝒪 d P_pel.α Q b N₁ r i_cut) : carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut))
    (y_g : carayolSimilAdelic D d → carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut → carayolAlg D (cmCompositum F d))
    (hy_g_adelic : ∀ g a, carayolDiagEmbE D _ (y_g g a) * (fOf g).x.val - carayolDiagEmbE D _ a.out.1 ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b)
    (heDual_adelic : ∀ g (t : carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁), let x_t := ((eDual (fOf g)).symm (eDual_1 t)).out; carayolDiagEmbE D _ x_t.1 * (fOf g).x.val - carayolDiagEmbE D _ t.out.1 ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b) :
    let pt := fun n a ↦ carayolBetaPeriodMap (fOf n.1) n.2 (y_g n.1 a)
    (∀ n (t : carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁), pt n (carayolDualToLevel 𝒪 d P_pel.α Q b N₁ r i_cut t) - ((eT n).symm t).out.1 ∈ LOf n) ∧
    (∀ n, pt n (carayolDualToLevel 𝒪 d P_pel.α Q b N₁ r i_cut 0) ∈ LOf n) ∧
    (∀ n (a₁ a₂ : carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut), pt n (a₁ + a₂) - (pt n a₁ + pt n a₂) ∈ LOf n) ∧
    (∀ n (c : 𝓞 (cmCompositum F d)) (a : carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut), pt n (hMod.smul c a) - Fcm n c (pt n a) ∈ LOf n) := by
  let ℳ := carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b; let I := carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut; intro pt
  have hpt_dual (n) (t : carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁) : pt n (carayolDualToLevel 𝒪 d P_pel.α Q b N₁ r i_cut t) - ((eT n).symm t).out.1 ∈ LOf n := by
    let a := carayolDualToLevel 𝒪 d P_pel.α Q b N₁ r i_cut t; let x_t := ((eDual (fOf n.1)).symm (eDual_1 t)).out
    have hx_t_eq : QuotientAddGroup.mk ⟨carayolBetaPeriodMap (fOf n.1) n.2 x_t.1, (hDual_iff n x_t.1).mpr x_t.2⟩ = (eT n).symm t := by
      apply (eT n).injective; rw [heT_apply]; dsimp only [x_t]; rw [Submodule.Quotient.mk_out, (eDual (fOf n.1)).apply_symm_apply, eDual_1.symm_apply_apply, (eT n).apply_symm_apply]
    have hl₀ : -(carayolBetaPeriodMap (fOf n.1) n.2 x_t.1) + ((eT n).symm t).out.1 ∈ LOf n :=
      QuotientAddGroup.eq.mp (hx_t_eq.trans (QuotientAddGroup.out_eq' ((eT n).symm t)).symm)
    have hdiff_t : carayolBetaPeriodMap (fOf n.1) n.2 x_t.1 - ((eT n).symm t).out.1 ∈ LOf n := by simpa [sub_eq_add_neg, add_comm] using (LOf n).neg_mem hl₀
    have ha_t_frame : a.out.1 - t.out.1 ∈ carayolSelfDualFrameLat 𝒪 d P_pel.α Q b 1 := by
      have hq : Submodule.Quotient.mk (R := ℤ) a.out = (Submodule.Quotient.mk (R := ℤ) ⟨t.out.1, Submodule.smul_mem _ _ t.out.2⟩ : I) := by
        rw [Submodule.Quotient.mk_out, submoduleQuotient_mk_eq_quotientAddGroup_mk]; dsimp only [a]; conv_lhs => rw [← QuotientAddGroup.out_eq' t]
        rfl
      rw [Submodule.Quotient.eq] at hq; exact hq
    have ha_adelic : carayolDiagEmbE D _ (y_g n.1 a) * (fOf n.1).x.val - carayolDiagEmbE D _ t.out.1 ∈ ℳ := by
      have hsub : carayolDiagEmbE D _ a.out.1 - carayolDiagEmbE D _ t.out.1 ∈ ℳ := by change carayolDiagEmbE D _ (a.out.1 - t.out.1) * (1 : carayolAdelicUnits D _).val ∈ ℳ at ha_t_frame; rwa [Units.val_one, mul_one, map_sub] at ha_t_frame
      have hsum := ℳ.add_mem (hy_g_adelic n.1 a) hsub; rwa [sub_add_sub_cancel] at hsum
    have h_in_frame : y_g n.1 a - x_t.1 ∈ carayolSelfDualFrameLat 𝒪 d P_pel.α Q b (fOf n.1).x := by
      have hsub := ℳ.sub_mem ha_adelic (heDual_adelic n.1 t); change carayolDiagEmbE D _ (y_g n.1 a - x_t.1) * (fOf n.1).x.val ∈ ℳ; rw [map_sub, sub_mul]; rwa [sub_sub_sub_cancel_right] at hsub
    have hadd := (LOf n).add_mem (by rw [← hΦ_sub n]; exact (hL_iff n (y_g n.1 a - x_t.1)).mpr h_in_frame : pt n a - carayolBetaPeriodMap (fOf n.1) n.2 x_t.1 ∈ LOf n) hdiff_t
    rwa [sub_add_sub_cancel] at hadd
  have hpt_zero (n) : pt n (carayolDualToLevel 𝒪 d P_pel.α Q b N₁ r i_cut 0) ∈ LOf n := by
    have h_out0 : ((eT n).symm 0).out.1 ∈ LOf n := by
      have hz : (eT n).symm 0 = 0 := by have h := (eT n).symm.map_add 0 0; rw [zero_add] at h; exact add_right_cancel (h.symm.trans (zero_add _).symm)
      have hq : (QuotientAddGroup.mk ((eT n).symm 0).out : CarayolDualTorsion (B n)) = 0 := by rw [QuotientAddGroup.out_eq', hz]
      rwa [QuotientAddGroup.eq_zero_iff] at hq
    have hadd := (LOf n).add_mem (hpt_dual n 0) h_out0; rwa [sub_add_cancel] at hadd
  have hpt_cm (n) (c : 𝓞 (cmCompositum F d)) (a : I) : pt n (hMod.smul c a) - Fcm n c (pt n a) ∈ LOf n := by
    let E := cmCompositum F d; let c₀ : carayolAlg D E := ⟨(c : E), 0, 0, 0⟩
    have hc_ord : carayolDiagEmbE D E c₀ ∈ adelicCarayolOrder 𝒪 d := fun w ↦ Subring.subset_closure (Or.inr ⟨c₀, Subring.subset_closure (Or.inl ⟨c, rfl⟩), rfl⟩)
    have hc_smul (y : carayolAlg D E) : (c : E) • y = c₀ * y := by rcases y with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [c₀, E, Algebra.smul_def]
    have hc_comm (z : carayolAdelicAlg D E) : carayolDiagEmbE D E c₀ * z = z * carayolDiagEmbE D E c₀ := by rcases z with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [c₀, E, carayolDiagEmbE, quatMap] <;> ring
    have ha_sm : (hMod.smul c a).out.1 - (c : E) • a.out.1 ∈ carayolSelfDualFrameLat 𝒪 d P_pel.α Q b 1 := by
      have hq : Submodule.Quotient.mk (R := ℤ) (hMod.smul c a).out = (Submodule.Quotient.mk (R := ℤ) ⟨(c : E) • a.out.1, (carayolLevelQuot_smul_mem 𝒪 d P_pel.α_herm hP_unit N₁ r i_cut c).1 a.out.1 a.out.2⟩ : I) := by
        rw [Submodule.Quotient.mk_out]; conv_lhs => rw [← Submodule.Quotient.mk_out (R := ℤ) a, submoduleQuotient_mk_eq_quotientAddGroup_mk]
        rw [submoduleQuotient_mk_eq_quotientAddGroup_mk]; exact hMod_spec c a.out
      rw [Submodule.Quotient.eq] at hq; exact hq
    have hdiff1 : carayolDiagEmbE D E (y_g n.1 (hMod.smul c a)) * (fOf n.1).x.val - carayolDiagEmbE D E ((c : E) • a.out.1) ∈ ℳ := by
      have h2 : carayolDiagEmbE D E (hMod.smul c a).out.1 - carayolDiagEmbE D E ((c : E) • a.out.1) ∈ ℳ := by
        change carayolDiagEmbE D E ((hMod.smul c a).out.1 - (c : E) • a.out.1) * (1 : carayolAdelicUnits D E).val ∈ ℳ at ha_sm; rwa [Units.val_one, mul_one, map_sub] at ha_sm
      have hsum := ℳ.add_mem (hy_g_adelic n.1 (hMod.smul c a)) h2; rwa [sub_add_sub_cancel] at hsum
    have hdiff2 : carayolDiagEmbE D E ((c : E) • y_g n.1 a) * (fOf n.1).x.val - carayolDiagEmbE D E ((c : E) • a.out.1) ∈ ℳ := by
      have hstab := (carayolCongruenceSimil_open_and_stab 𝒪 d P_pel.α Q b one_pos).2.1 _ (hy_g_adelic n.1 a) _ hc_ord
      dsimp only [E] at *; rw [sub_mul, mul_assoc, ← hc_comm (fOf n.1).x.val, ← mul_assoc, ← hc_comm (carayolDiagEmbE D _ (y_g n.1 a)), ← hc_comm (carayolDiagEmbE D _ a.out.1), ← map_mul, ← map_mul, ← hc_smul, ← hc_smul] at hstab; exact hstab
    have h_in_frame : y_g n.1 (hMod.smul c a) - (c : E) • y_g n.1 a ∈ carayolSelfDualFrameLat 𝒪 d P_pel.α Q b (fOf n.1).x := by
      have hsub := ℳ.sub_mem hdiff1 hdiff2; change carayolDiagEmbE D _ (y_g n.1 (hMod.smul c a) - (c : E) • y_g n.1 a) * (fOf n.1).x.val ∈ ℳ; rw [map_sub, sub_mul]; rwa [sub_sub_sub_cancel_right] at hsub
    have hΦ_in := (hL_iff n _).mpr h_in_frame; rwa [hΦ_sub n, ← hFcm_Φ n c (y_g n.1 a)] at hΦ_in
  have hpt_add (n) (a₁ a₂ : I) : pt n (a₁ + a₂) - (pt n a₁ + pt n a₂) ∈ LOf n := by
    have hab : (a₁ + a₂).out.1 - (a₁.out.1 + a₂.out.1) ∈ carayolSelfDualFrameLat 𝒪 d P_pel.α Q b 1 := by
      have hq : Submodule.Quotient.mk (R := ℤ) (a₁ + a₂).out = (Submodule.Quotient.mk (R := ℤ) (a₁.out + a₂.out) : I) := by
        rw [Submodule.Quotient.mk_out, Submodule.Quotient.mk_add, Submodule.Quotient.mk_out, Submodule.Quotient.mk_out]
      rw [Submodule.Quotient.eq] at hq; exact hq
    have hdiff1 : carayolDiagEmbE D _ (y_g n.1 (a₁ + a₂)) * (fOf n.1).x.val - carayolDiagEmbE D _ (a₁.out.1 + a₂.out.1) ∈ ℳ := by
      have h2 : carayolDiagEmbE D _ (a₁ + a₂).out.1 - carayolDiagEmbE D _ (a₁.out.1 + a₂.out.1) ∈ ℳ := by
        change carayolDiagEmbE D _ ((a₁ + a₂).out.1 - (a₁.out.1 + a₂.out.1)) * (1 : carayolAdelicUnits D _).val ∈ ℳ at hab; rwa [Units.val_one, mul_one, map_sub] at hab
      have hsum := ℳ.add_mem (hy_g_adelic n.1 (a₁ + a₂)) h2; rwa [sub_add_sub_cancel] at hsum
    have hdiff2 : carayolDiagEmbE D _ (y_g n.1 a₁ + y_g n.1 a₂) * (fOf n.1).x.val - carayolDiagEmbE D _ (a₁.out.1 + a₂.out.1) ∈ ℳ := by
      have hsum := ℳ.add_mem (hy_g_adelic n.1 a₁) (hy_g_adelic n.1 a₂); rw [map_add, map_add, add_mul]; convert hsum using 1; abel
    have h_in_frame : y_g n.1 (a₁ + a₂) - (y_g n.1 a₁ + y_g n.1 a₂) ∈ carayolSelfDualFrameLat 𝒪 d P_pel.α Q b (fOf n.1).x := by
      have hsub := ℳ.sub_mem hdiff1 hdiff2; change carayolDiagEmbE D _ (y_g n.1 (a₁ + a₂) - (y_g n.1 a₁ + y_g n.1 a₂)) * (fOf n.1).x.val ∈ ℳ; rw [map_sub, sub_mul]; rwa [sub_sub_sub_cancel_right] at hsub
    have hΦ0 : carayolBetaPeriodMap (fOf n.1) n.2 0 = 0 := by have h := hΦ_sub n 0 0; simpa using h
    have hΦ_add (x y) : carayolBetaPeriodMap (fOf n.1) n.2 (x + y) = carayolBetaPeriodMap (fOf n.1) n.2 x + carayolBetaPeriodMap (fOf n.1) n.2 y := by
      have h1 := hΦ_sub n x (-y); have h2 := hΦ_sub n 0 y; rw [hΦ0, zero_sub, zero_sub] at h2; rwa [sub_neg_eq_add, h2, sub_neg_eq_add] at h1
    have hΦ_in := (hL_iff n _).mpr h_in_frame; rwa [hΦ_sub n, hΦ_add] at hΦ_in
  exact ⟨hpt_dual, hpt_zero, hpt_add, hpt_cm⟩


end Lib.HilbertGalois.Carayol
