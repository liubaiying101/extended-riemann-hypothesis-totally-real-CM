module

public import Lib.HilbertGalois.Carayol.CarayolFiniteDenseAux1
public import Lib.HilbertGalois.Carayol.CarayolGoodLocalization
import Lib.General.Geometry.GaloisCovers
import Lib.HilbertGalois.Carayol.CarayolAnalyticThetaHol
import Lib.HilbertGalois.Carayol.CarayolArcGoodReduction
import Lib.HilbertGalois.Carayol.CarayolComplexCutOut
import Lib.HilbertGalois.Carayol.CarayolFiniteDenseAux2
import Lib.HilbertGalois.Carayol.CarayolFiniteDenseAux3
import Lib.HilbertGalois.Carayol.CarayolSelfDualOrder
import Lib.HilbertGalois.Carayol.CarayolSimilCosetFinite
import Mathlib.Algebra.Ring.IsFormallyReal
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Finite dense family and flat closure on the Carayol base scheme
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Submodule MonoidalCategory
  CartesianMonoidalCategory
open scoped NumberField ComplexOrder Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private structure CarayolPointBundle {D : QuatAlg F} {τ₀ : InfinitePlace F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ} (P_pel : CarayolPELDatum F D τ₀ (cmCompositum F d))
    (Q : Finset ℕ) (b : ℕ → ℤ) (N₁ r : ℕ) (f : CarayolSignedFrame d e₀) (z : UpperHalfPlane)
    (L : Submodule ℤ (carayolTangentSpace F)) (L_f : Submodule ℤ (carayolAlg D (cmCompositum F d))) (K_f : Submodule ℤ L_f) where
  B₀ : New.ThetaTori.LatticeForm L
  Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)
  hact₀ : New.ThetaTori.IsHermitianAction L B₀ Fcm (carayolHalfInt F d)
  B : New.ThetaTori.LatticeForm L
  hact : New.ThetaTori.IsHermitianAction L B Fcm (carayolHalfInt F d)
  hB_nsmul : B = (r ^ 2) • B₀
  hB : ∀ u v, B u v = carayolHermitianPair d e₀ P_pel.α.val (fun _ ↦ -1) N₁ z u v
  hFcm : ∀ c u, Fcm c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u
  hΦ_sub : ∀ a₁ a₂, carayolBetaPeriodMap f z (a₁ - a₂) = carayolBetaPeriodMap f z a₁ - carayolBetaPeriodMap f z a₂
  hΦ_qsmul : ∀ (q : ℚ) (a), carayolBetaPeriodMap f z (q • a) = q • carayolBetaPeriodMap f z a
  hriem : ∀ a₁ a₂, B.riemannForm (carayolBetaPeriodMap f z a₁) (carayolBetaPeriodMap f z a₂) = (N₁ : ℝ) * (carayolBetaForm P_pel.α f.β.val a₁ a₂ : ℝ)
  hDual_iff : ∀ y, carayolBetaPeriodMap f z y ∈ B.dualLattice ↔ y ∈ L_f
  hL_iff : ∀ y, carayolBetaPeriodMap f z y ∈ L ↔ y ∈ carayolSelfDualFrameLat 𝒪 d P_pel.α Q b f.x
  hFcm_Φ : ∀ c y, Fcm c (carayolBetaPeriodMap f z y) = carayolBetaPeriodMap f z ((c : cmCompositum F d) • y)
  hDual_surj : ∀ v ∈ B.dualLattice, ∃ y ∈ L_f, carayolBetaPeriodMap f z y = v
  ψ : (L_f ⧸ K_f) ≃+ CarayolDualTorsion B
  hψ : ∀ (y : L_f) (hy : carayolBetaPeriodMap f z y.1 ∈ B.dualLattice), ψ.toEquiv.toFun (Submodule.Quotient.mk (R := ℤ) y) = QuotientAddGroup.mk ⟨carayolBetaPeriodMap f z y.1, hy⟩

private lemma carayol_point_bundle {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ} (P_pel : CarayolPELDatum F D τ₀ (cmCompositum F d))
    (hP_0 : (((-1 : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ P_pel.α.val)).PosDef) (hP_ram : ∀ τ : InfinitePlace F, τ ≠ τ₀ → ((-1 : ℂ) • ramQuatToMat F d τ P_pel.α.val).PosDef)
    {Q : Finset ℕ} {b : ℕ → ℤ} (hP_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧ carayolEvalAtE D _ w (carayolDiagEmbE D _ (P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    {N₀ r : ℕ} (hr_pos : 0 < r) (hN₀_pos : 0 < N₀) (hN₀_pair : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b, ∀ v ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b, carayolAdelicPairing P_pel.α u (N₀ • v) = 1)
    (f : CarayolSignedFrame d e₀) (z : UpperHalfPlane) (L : Submodule ℤ (carayolTangentSpace F))
    (L_f : Submodule ℤ (carayolAlg D (cmCompositum F d))) (K_f : Submodule ℤ L_f)
    (hL : L = carayolBetaPeriodLattice 𝒪 d P_pel.α Q b f z) (hLf : L_f = carayolFrameDualLat 𝒪 d P_pel.α Q b (r ^ 2 * N₀) f)
    (hKf : K_f = (carayolSelfDualFrameLat 𝒪 d P_pel.α Q b f.x).comap L_f.subtype) : Nonempty (CarayolPointBundle 𝒪 d P_pel Q b (r ^ 2 * N₀) r f z L L_f K_f) := by
  subst hL; subst hLf; subst hKf
  obtain ⟨B₀, Fcm₀, hB₀, hFcm₀, ⟨hact₀⟩, -⟩ := exists_carayolBeta_hermitianAction_and_dualEquiv hindef 𝒪 d P_pel hP_0 hP_ram hP_unit hN₀_pos hN₀_pair f z
  let B : New.ThetaTori.LatticeForm (carayolBetaPeriodLattice 𝒪 d P_pel.α Q b f z) := (r ^ 2) • B₀
  have hB (u v) : B u v = carayolHermitianPair d e₀ P_pel.α.val (fun _ ↦ -1) (r ^ 2 * N₀) z u v := by simp only [B, smul_apply, hB₀, carayolHermitianPair, Nat.cast_mul, nsmul_eq_mul]; push_cast; ring
  let hact := hact₀.nsmul (pow_ne_zero 2 hr_pos.ne')
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, ψ, hψ⟩ := carayolBeta_riemannForm_and_dual hindef 𝒪 d P_pel.α hP_0 hP_ram Q b f z B hB Fcm₀ hFcm₀ hact
  exact ⟨⟨B₀, Fcm₀, hact₀, B, hact, rfl, hB, hFcm₀, h1, h2, h3, h4, h5, h6, h7, ψ, fun y hy ↦ (congrArg ψ (submoduleQuotient_mk_eq_quotientAddGroup_mk _ y)).trans (hψ y hy)⟩⟩

omit [NumberField.IsTotallyReal F] in
private lemma carayol_lagrangian_at (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {L : Submodule ℤ (carayolTangentSpace F)} [New.IsFullRankLattice L] {Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    {B₀ B : New.ThetaTori.LatticeForm L} (hact₀ : New.ThetaTori.IsHermitianAction L B₀ Fcm (carayolHalfInt F d)) (r : ℕ) (hr : 3 ≤ r) (hB_eq : B = (r ^ 2) • B₀) :
    ∃ Λ : AddSubgroup (CarayolDualTorsion B), (∀ x, r • x = 0 → x ∈ Λ) ∧
      (∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔ ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1) := by
  subst hB_eq; exact exists_lagrangian_containing_torsion hact₀ r (by omega)

omit [NumberField.IsTotallyReal F] in
private lemma carayol_nonvan_at (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {L : Submodule ℤ (carayolTangentSpace F)} [New.IsFullRankLattice L] {Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    {B₀ B : New.ThetaTori.LatticeForm L} (hact₀ : New.ThetaTori.IsHermitianAction L B₀ Fcm (carayolHalfInt F d))
    (hact : New.ThetaTori.IsHermitianAction L B Fcm (carayolHalfInt F d)) {r : ℕ} (hr : 2 ≤ r) (hB_eq : B = (r ^ 2) • B₀)
    (hodd : Odd (Nat.card (CarayolDualTorsion B))) {Λ : AddSubgroup (CarayolDualTorsion B)}
    (hΛ : ∀ x : B.dualLattice, QuotientAddGroup.mk x ∈ Λ ↔ ∀ y : B.dualLattice, QuotientAddGroup.mk y ∈ Λ → B.riemannPhase x y = 1)
    {θ₀ : carayolTangentSpace F → ℂ} (hθ₀_mem : θ₀ ∈ B.thetaSpace (L := lagrangianLattice B Λ) (carayolRescaledAction hact hodd).multiplier)
    (hθ₀_ne : θ₀ ≠ 0) (v : carayolTangentSpace F) : ∃ t : CarayolDualTorsion B, carayolThetaCoord (carayolRescaledAction hact hodd) θ₀ t v ≠ 0 := by
  subst hB_eq; let h₁ := carayolRescaledAction hact hodd
  let h₀_res : New.ThetaTori.IsHermitianAction L B₀ Fcm (carayolRescaledBeta ((r ^ 2) • B₀) (carayolHalfInt F d)) :=
    { map_mem := hact₀.map_mem, conj_symm := hact₀.conj_symm, pos := hact₀.pos, adjoint := hact₀.adjoint,
      riemannForm_integral := hact₀.riemannForm_integral, star_eq_one_sub := h₁.star_eq_one_sub }
  exact carayolThetaCoord_basepoint_free h₀_res hr hΛ hθ₀_mem hθ₀_ne v

theorem exists_carayol_finite_dense_and_flatClosure {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF2 : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder)
    (d : ℕ) [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (P_pel : CarayolPELDatum F D τ₀ (cmCompositum F d))
    (hP_0 : (((-1 : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ P_pel.α.val)).PosDef)
    (hP_ram : ∀ τ : InfinitePlace F, τ ≠ τ₀ → ((-1 : ℂ) • ramQuatToMat F d τ P_pel.α.val).PosDef)
    (Q : Finset ℕ) (h2Q : 2 ∈ Q) (hQ : ∀ q ∈ Q, q.Prime ∧ New.chiK d q = 1) (b : ℕ → ℤ)
    (hb : ∀ q ∈ Q, ((q : 𝓞 (cmCompositum F d)) ∣ (carayolHalfInt F d - (b q : 𝓞 _)) *
      (star (carayolHalfInt F d) - (b q : 𝓞 _))) ∧
      IsCoprime (carayolHalfInt F d - (b q : 𝓞 _)) (star (carayolHalfInt F d) - (b q : 𝓞 _)))
    (hP_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    (S_bad : Finset (New.FinPlace F)) {r : ℕ} (hr3 : 3 ≤ r) (hr_odd : Odd r) (hQ_r : ∀ q ∈ Q, ¬ q ∣ r)
    (hw_ex : ∀ N_T : ℕ, (∀ q ∈ Q, ¬ q ∣ N_T) → ∃ w, CarayolGoodPlace D d S_bad r N_T w) :
    ∃ (N₀ i_cut : ℕ) (hw : ∃ w, CarayolGoodPlace D d S_bad r
        (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) w),
      let J := carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀)
      let I := carayolLevelQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut
      let R := carayolGoodLocRing D d S_bad r (Nat.card J) hw
      let fOf : carayolSimilAdelic D d → CarayolSignedFrame d e₀ :=
        fun g ↦ carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g
      let LOf : carayolSimilAdelic D d × UpperHalfPlane → Submodule ℤ (carayolTangentSpace F) :=
        fun p ↦ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf p.1) p.2
      ∃ (C : CarayolComplexPointData F d R) (hJ : C.J = J) (hI : C.I = I)
        (hκ : C.κ = (carayolSimilAdelic D d × UpperHalfPlane))
        (M : Over (Spec (CommRingCat.of R))) (_ : IsProper M.hom) (_ : AlgebraicGeometry.IsReduced M.left)
        (_ : New.Variety.HasProjEmbedding M.hom) (η : C.κ → (Spec (CommRingCat.of ℂ) ⟶ M.left))
        (P : C.I → New.LineBundle M.left C.J) (ι : Type) (_ : Finite ι) (j : ι → C.κ)
        (A : Over M.left) (N : New.LineBundle A.left C.J)
        (e : ∀ n : C.κ, carayolTangentSpace F → (Over.mk (η n) ⟶ A))
        (_ : Finite J) (Lg : AddSubgroup J) (hMod : Module (𝓞 (cmCompositum F d)) I)
        (B : ∀ n : C.κ, New.ThetaTori.LatticeForm (LOf (hκ.mp n)))
        (Fcm : C.κ → 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
        (hact : ∀ n, New.ThetaTori.IsHermitianAction (LOf (hκ.mp n)) (B n) (Fcm n) (carayolHalfInt F d))
        (hodd : ∀ n, Odd (Nat.card (CarayolDualTorsion (B n))))
        (eT : ∀ n, CarayolDualTorsion (B n) ≃+ J)
        (θ₀ : C.κ → carayolTangentSpace F → ℂ) (pt : C.κ → I → carayolTangentSpace F),
        0 < N₀ ∧ (∀ q ∈ Q, ¬ q ∣ Nat.card J) ∧ Odd (Nat.card J) ∧
        (∀ c, C.emb c = cmEmbAt F d τ₀ (c : cmCompositum F d)) ∧
        New.IsSeparatingFamily η ∧ (∀ n, η n ≫ M.hom = Spec.map C.emb) ∧
        (∀ a, (P a).IsLinearSystem) ∧ (New.LineBundle.pi P).IsProjEmbedding M.hom ∧
        (∀ n a, (P a).IsHomogeneousCoords (η n) (C.levelCoords n a)) ∧
        New.IsDenseFamily (fun i : ι ↦ η (j i)) ∧
        (∀ (i : ι) (z' : UpperHalfPlane),
          η (j i) (IsLocalRing.closedPoint ℂ) ⤳ η (hκ.symm.mp ((hκ.mp (j i)).1, z')) (IsLocalRing.closedPoint ℂ)) ∧
        New.Variety.ThetaNull.IsFlatClosure C.fiberCoords N e ∧
        (∀ n u v, B n u v = carayolHermitianPair d e₀ P_pel.α.val (fun _ ↦ -1) (r ^ 2 * N₀) (hκ.mp n).2 u v) ∧
        (∀ n c u, Fcm n c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d (hκ.mp n).2 c u) ∧
        (∀ c : 𝓞 (cmCompositum F d), ∃ φ_c : J →+ J,
          ∀ (n : C.κ) (x : (B n).dualLattice) (hx : Fcm n c x.1 ∈ (B n).dualLattice),
            eT n (QuotientAddGroup.mk ⟨Fcm n c x.1, hx⟩) = φ_c (eT n (QuotientAddGroup.mk x))) ∧
        (∀ q : carayolAlg D (cmCompositum F d),
          q ∈ carayolOrder 𝒪 d → carayolInv P_pel.α q ∈ carayolOrder 𝒪 d →
          ∃ φ_q : J →+ J,
            ∀ (n : C.κ) (x : (B n).dualLattice)
              (hx : carayolQuatActionFun d e₀ (hκ.mp n).2 q x.1 ∈ (B n).dualLattice),
              eT n (QuotientAddGroup.mk ⟨carayolQuatActionFun d e₀ (hκ.mp n).2 q x.1, hx⟩) =
                φ_q (eT n (QuotientAddGroup.mk x))) ∧
        (∀ n (x : (B n).dualLattice), QuotientAddGroup.mk x ∈ Lg.comap (eT n).toAddMonoidHom ↔
          ∀ y : (B n).dualLattice, QuotientAddGroup.mk y ∈ Lg.comap (eT n).toAddMonoidHom → (B n).riemannPhase x y = 1) ∧
        (∀ n, carayolRTorsionLattice (LOf (hκ.mp n)) r ≤ lagrangianLattice (B n) (Lg.comap (eT n).toAddMonoidHom)) ∧
        (∀ n, θ₀ n ∈ (B n).thetaSpace (L := lagrangianLattice (B n) (Lg.comap (eT n).toAddMonoidHom))
          (carayolRescaledAction (hact n) (hodd n)).multiplier ∧ θ₀ n ≠ 0) ∧
        (∀ n (t : J), pt n (carayolDualToLevel 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut t) - ((eT n).symm t).out.1 ∈ LOf (hκ.mp n)) ∧
        (∀ n, pt n (carayolDualToLevel 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut 0) ∈ LOf (hκ.mp n)) ∧
        (∀ n (a₁ a₂ : I), pt n (a₁ + a₂) - (pt n a₁ + pt n a₂) ∈ LOf (hκ.mp n)) ∧
        (∀ n (c : 𝓞 (cmCompositum F d)) (a : I), pt n (hMod.smul c a) - Fcm n c (pt n a) ∈ LOf (hκ.mp n)) ∧
        (∀ n u (t : C.J), C.fiberCoords n u t = carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm (hJ.mp t)) u) ∧
        (∀ n (a : C.I) (t : C.J), C.levelCoords n a t = C.fiberCoords n (pt n (hI.mp a)) t) ∧
        (∀ (g : carayolSimilAdelic D d) (z₀ : UpperHalfPlane),
          New.HolomorphicAt (fun w : ℂ ↦ if hw : 0 < w.im then η (hκ.symm.mp (g, ⟨w, hw⟩)) else η (hκ.symm.mp (g, z₀))) (z₀ : ℂ) ∧
          ∃ c : ℂ × carayolTangentSpace F → ℂ,
            (∀ᶠ w : ℂ in nhds (z₀ : ℂ), ∀ u : carayolTangentSpace F, IsUnit (c (w, u))) ∧
            ∀ (u₀ : carayolTangentSpace F) (t : C.J), AnalyticAt ℂ (fun p : ℂ × carayolTangentSpace F ↦
              if hw : 0 < p.1.im then c p * C.fiberCoords (hκ.symm.mp (g, ⟨p.1, hw⟩)) p.2 t else 0) ((z₀ : ℂ), u₀)) ∧
        Nonempty (CarayolBaseAdelicCompat 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut fOf
          (fun n ↦ B (hκ.symm.mp n)) (fun n ↦ eT (hκ.symm.mp n)) (fun n ↦ pt (hκ.symm.mp n))) := by
  classical
  obtain ⟨N₀, hN₀_pos, -, hN₀_pair, hN₀_le, hfin₀, hQ₀⟩ := exists_carayolSelfDual_scale_and_coprime_dual 𝒪 d P_pel.α_herm hQ b hb
  have hodd₀ : Odd (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b N₀)) := (Nat.even_or_odd _).resolve_left fun h ↦ hQ₀ 2 h2Q (even_iff_two_dvd.mp h)
  have hr1 : 1 < r := by omega
  have hr_pos : 0 < r := by omega
  let N₁ := r ^ 2 * N₀; have hN₁_pos : 0 < N₁ := by positivity
  obtain ⟨hfinJ, hoddJ, hQ₁⟩ := finite_and_odd_dualQuot_r2 𝒪 d (fun q hq ↦ (hQ q hq).1) hN₀_pos hr_odd hr_pos hQ_r hN₀_le hfin₀ hodd₀ hQ₀
  let J := carayolBaseDualQuot 𝒪 d P_pel.α Q b N₁; let hw := hw_ex (Nat.card J) hQ₁
  let R := carayolGoodLocRing D d S_bad r (Nat.card J) hw; let σ := carayolConcreteRanks 𝒪 d P_pel.α Q b N₁ r
  obtain ⟨i_cut, hdeg⟩ := (New.Variety.ThetaNull.eventually_isCutDegree J r σ).exists
  let I := carayolLevelQuot 𝒪 d P_pel.α Q b N₁ r i_cut; have hfinI : Finite I := finite_carayolLevelQuot 𝒪 d hr_pos i_cut hfinJ
  obtain ⟨hMod, hMod_spec⟩ := exists_carayolLevelQuot_module 𝒪 d P_pel.α_herm (Q := Q) (b := b) hP_unit N₁ r i_cut
  let : Fintype J := Fintype.ofFinite J; let : Fintype I := Fintype.ofFinite I
  let f1 := carayolSignedFrameOne hindef d e₀; let fOf : carayolSimilAdelic D d → CarayolSignedFrame d e₀ := fun g ↦ carayolSignedFrameMulSimil f1 g
  let LOf : carayolSimilAdelic D d × UpperHalfPlane → Submodule ℤ (carayolTangentSpace F) := fun p ↦ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b (fOf p.1) p.2
  have hL_full (n) : New.IsFullRankLattice (LOf n) := carayolBetaPeriodLattice_isFullRank hindef 𝒪 d P_pel.α Q b (fOf n.1) n.2
  have h_pair_pow (k : ℕ) : ∀ u ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b, ∀ v ∈ carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b,
      carayolAdelicPairing P_pel.α u ((k * N₀) • v) = 1 := fun u hu v hv ↦ by
    rw [show (k * N₀) • v = N₀ • (k • v) from by simp only [← Nat.cast_smul_eq_nsmul ℤ, Nat.cast_mul, mul_comm (k : ℤ), mul_smul]]
    exact hN₀_pair u hu (k • v) (AddSubgroup.nsmul_mem _ hv k)
  have hN₁_pair := h_pair_pow (r ^ 2)
  have h_base_eq : carayolBaseDualLat 𝒪 d P_pel.α Q b N₁ = carayolFrameDualLat 𝒪 d P_pel.α Q b N₁ f1 := by
    ext y; refine forall₂_congr fun a ha ↦ exists_congr fun m ↦ ?_
    have hR : P_pel.α.val * (P_pel.α⁻¹ : _).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hf : carayolForm P_pel.α (carayolTwistSkew F D d P_pel.α) a y = carayolBetaForm P_pel.α f1.β.val a y := by
      simp only [carayolForm, carayolTwistSkew, carayolInv, carayolBetaForm, f1, carayolSignedFrameOne, Units.val_one, mul_assoc]
      congr 2; rw [← mul_assoc P_pel.α.val, hR, one_mul]
    rw [hf]
  let ℳ := carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b
  choose eDual hDual_mem hDual_spec using fun f : CarayolSignedFrame d e₀ ↦
    carayolFrameLevel_equiv_adelic 𝒪 d P_pel.α Q b N₁ 1 hN₁_pair f (carayolFrameDualLat 𝒪 d P_pel.α Q b N₁ f) (fun _ ↦ by rw [Nat.cast_one, one_smul])
  obtain ⟨eDual_1, hDual1_mem, hDual1_spec⟩ := carayolFrameLevel_equiv_adelic 𝒪 d P_pel.α Q b N₁ 1 hN₁_pair f1
    (carayolBaseDualLat 𝒪 d P_pel.α Q b N₁) (fun _ ↦ by rw [Nat.cast_one, one_smul, h_base_eq])
  obtain ⟨eLev_1, hLev1_mem, hLev1_spec⟩ := carayolFrameLevel_equiv_adelic 𝒪 d P_pel.α Q b N₁ (r ^ i_cut) hN₁_pair f1
    (carayolLevelLat 𝒪 d P_pel.α Q b N₁ r i_cut) (fun _ ↦ by simp [carayolLevelLat, h_base_eq])
  let L_lev (f : CarayolSignedFrame d e₀) : Submodule ℤ (carayolAlg D (cmCompositum F d)) :=
    { carrier := {y | ((r ^ i_cut : ℕ) : ℤ) • y ∈ carayolFrameDualLat 𝒪 d P_pel.α Q b N₁ f}
      zero_mem' := by simp, add_mem' := @fun _ _ ha hb ↦ by rw [Set.mem_ofPred_eq, smul_add]; exact add_mem ha hb
      smul_mem' := @fun n y hy ↦ by rw [Set.mem_ofPred_eq, smul_comm]; exact smul_mem _ n hy }
  choose eLev hLev_mem hLev_spec using fun f : CarayolSignedFrame d e₀ ↦
    carayolFrameLevel_equiv_adelic 𝒪 d P_pel.α Q b N₁ (r ^ i_cut) hN₁_pair f (L_lev f) (fun _ ↦ Iff.rfl)
  let eI_g (g : carayolSimilAdelic D d) : I ≃+ _ := eLev_1.trans (eLev (fOf g)).symm
  let y_g (g : carayolSimilAdelic D d) (a : I) : carayolAlg D (cmCompositum F d) := (eI_g g a).out.1
  have hy_g_adelic (g : carayolSimilAdelic D d) (a : I) : carayolDiagEmbE D _ (y_g g a) * (fOf g).x.val - carayolDiagEmbE D _ a.out.1 ∈ ℳ :=
    carayol_frame_quot_adelic_sub 𝒪 d P_pel.α Q b (f₁ := f1) (f := fOf g) rfl eLev_1 (eLev (fOf g)) hLev1_mem hLev1_spec (hLev_mem (fOf g)) (hLev_spec (fOf g)) a
  have heDual_adelic (g : carayolSimilAdelic D d) (t : J) :
      let x_t := ((eDual (fOf g)).symm (eDual_1 t)).out; carayolDiagEmbE D _ x_t.1 * (fOf g).x.val - carayolDiagEmbE D _ t.out.1 ∈ ℳ :=
    carayol_frame_quot_adelic_sub 𝒪 d P_pel.α Q b (f₁ := f1) (f := fOf g) rfl eDual_1 (eDual (fOf g)) hDual1_mem hDual1_spec (hDual_mem (fOf g)) (hDual_spec (fOf g)) t
  let L_frame (f : CarayolSignedFrame d e₀) := carayolFrameDualLat 𝒪 d P_pel.α Q b N₁ f
  let K_frame (f : CarayolSignedFrame d e₀) := (carayolSelfDualFrameLat 𝒪 d P_pel.α Q b f.x).comap (L_frame f).subtype
  let pd (n : carayolSimilAdelic D d × UpperHalfPlane) :=
    (carayol_point_bundle hindef 𝒪 d P_pel hP_0 hP_ram hP_unit hr_pos hN₀_pos hN₀_pair (fOf n.1) n.2 (LOf n) (L_frame (fOf n.1)) (K_frame (fOf n.1)) rfl rfl rfl).some
  let B₀ (n) := (pd n).B₀; let Fcm (n) := (pd n).Fcm; let hact₀ (n) := (pd n).hact₀; let B (n) := (pd n).B; let hact (n) := (pd n).hact
  have hB_nsmul (n) := (pd n).hB_nsmul; have hB (n) := (pd n).hB; have hFcm (n) := (pd n).hFcm
  have hΦ_sub (n) := (pd n).hΦ_sub; have hΦ_qsmul (n) := (pd n).hΦ_qsmul; have hriem (n) := (pd n).hriem
  have hDual_iff (n) := (pd n).hDual_iff; have hL_iff (n) := (pd n).hL_iff; have hFcm_Φ (n) := (pd n).hFcm_Φ; have hDual_surj (n) := (pd n).hDual_surj
  let ψ (n) := (pd n).ψ; have hψ' (n) := (pd n).hψ
  let eDual' (f : CarayolSignedFrame d e₀) : (L_frame f ⧸ K_frame f) ≃+
      (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1 ⧸ (carayolSelfDualAdelicLat 𝒪 d P_pel.α Q b).comap (carayolAdelicDualLat' 𝒪 d P_pel.α Q b N₁ 1).subtype) := eDual f
  let eT (n : carayolSimilAdelic D d × UpperHalfPlane) : CarayolDualTorsion (B n) ≃+ J := (ψ n).symm.trans ((eDual' (fOf n.1)).trans eDual_1.symm)
  have hDual_spec' (f : CarayolSignedFrame d e₀) (y : L_frame f) :
      eDual' f (Submodule.Quotient.mk (R := ℤ) y) = QuotientAddGroup.mk ⟨carayolDiagEmbE D _ y.1 * f.x.val, hDual_mem f y⟩ :=
    (congrArg (eDual' f) (submoduleQuotient_mk_eq_quotientAddGroup_mk (K_frame f) y)).trans (hDual_spec f y)
  have heT_apply (n : carayolSimilAdelic D d × UpperHalfPlane) (y : L_frame (fOf n.1)) (hy : carayolBetaPeriodMap (fOf n.1) n.2 y.1 ∈ (B n).dualLattice) :
      eT n (QuotientAddGroup.mk ⟨carayolBetaPeriodMap (fOf n.1) n.2 y.1, hy⟩) = eDual_1.symm (eDual' (fOf n.1) (Submodule.Quotient.mk (R := ℤ) y)) :=
    (congrArg (eT n) (hψ' n y hy).symm).trans (congrArg (fun z ↦ eDual_1.symm (eDual' (fOf n.1) z)) ((ψ n).symm_apply_apply _))
  have hodd (n) : Odd (Nat.card (CarayolDualTorsion (B n))) := by rw [Nat.card_congr (eT n).toEquiv]; exact hoddJ
  let pt (n : carayolSimilAdelic D d × UpperHalfPlane) (a : I) : carayolTangentSpace F := carayolBetaPeriodMap (fOf n.1) n.2 (y_g n.1 a)
  let n₀ : carayolSimilAdelic D d × UpperHalfPlane := (1, ⟨Complex.I, zero_lt_one⟩); have _ := hL_full n₀
  obtain ⟨Λ₀, hΛ₀_tor, hΛ₀_lag⟩ := carayol_lagrangian_at d (hact₀ n₀) r (by omega) (hB_nsmul n₀)
  let Lg : AddSubgroup J := Λ₀.map (eT n₀).toAddMonoidHom
  have h_phase_compat {n₁ n₂ : carayolSimilAdelic D d × UpperHalfPlane} {x₁ y₁ : (B n₁).dualLattice} {x₂ y₂ : (B n₂).dualLattice}
      (hx : eT n₁ (QuotientAddGroup.mk x₁) = eT n₂ (QuotientAddGroup.mk x₂)) (hy : eT n₁ (QuotientAddGroup.mk y₁) = eT n₂ (QuotientAddGroup.mk y₂)) :
      (B n₁).riemannPhase x₁ y₁ = 1 ↔ (B n₂).riemannPhase x₂ y₂ = 1 :=
    carayol_phase_compat 𝒪 d P_pel Q b N₁ fOf L_frame K_frame LOf hL_full B Fcm hact hriem hDual_iff ψ hψ' eDual' hDual_mem hDual_spec' J eDual_1 hx hy
  obtain ⟨hΛ_all, hLr_all, hβ_stab⟩ := carayol_lagrangian_props d LOf hL_full B₀ B hB_nsmul Fcm hact₀ hact J eT n₀ Λ₀ hΛ₀_tor hΛ₀_lag Lg rfl h_phase_compat
  choose hθ_dim θ₀ hθ₀_mem hθ₀_ne using fun n ↦ exists_unique_lagrangianTheta (carayolRescaledAction (hact n) (hodd n)) (hΛ_all n) (hβ_stab n)
  have h_nonvan (n) (v : carayolTangentSpace F) : ∃ t : CarayolDualTorsion (B n), carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) t v ≠ 0 :=
    have _ := hL_full n; carayol_nonvan_at d (hact₀ n) (hact n) (by omega) (hB_nsmul n) (hodd n) (hΛ_all n) (hθ₀_mem n) (hθ₀_ne n) v
  let C : CarayolComplexPointData F d R :=
    { J := J, I := I, κ := carayolSimilAdelic D d × UpperHalfPlane, emb := CommRingCat.ofHom ((cmEmbAt F d τ₀).comp R.subtype)
      fiberCoords := fun n u t ↦ carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) u
      fiberCoords_ne := fun n u ↦ let ⟨t, ht⟩ := h_nonvan n u; Function.ne_iff.mpr ⟨eT n t, by simpa using ht⟩
      levelCoords := fun n a t ↦ carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) (pt n a)
      levelCoords_ne := fun n a ↦ let ⟨t, ht⟩ := h_nonvan n (pt n a); Function.ne_iff.mpr ⟨eT n t, by simpa using ht⟩ }
  obtain ⟨M, hM_proper, hM_red, hM_proj, η, P, h_sep, hη_over, hP_lin, hP_emb, hcoords⟩ := carayol_base_closure_with_piEmb C
  obtain ⟨heT_quat, heT_Fcm⟩ := carayol_eT_quat_and_Fcm hindef 𝒪 d P_pel hP_unit N₁ fOf L_frame K_frame LOf B Fcm hFcm hDual_iff hDual_surj eDual' hDual_mem hDual_spec' J eDual_1 eT heT_apply
  obtain ⟨hpt_dual, hpt_zero, hpt_add, hpt_cm⟩ := carayol_hpt_dual_zero_cm 𝒪 d P_pel hP_unit N₁ r i_cut fOf L_frame K_frame LOf B Fcm hDual_iff hL_iff hΦ_sub hFcm_Φ eDual' eDual_1 eT heT_apply hMod hMod_spec y_g hy_g_adelic heDual_adelic
  have h_an (g : carayolSimilAdelic D d) (z₀ : UpperHalfPlane) :
      New.HolomorphicAt (fun w : ℂ ↦ if hw : 0 < w.im then η (g, ⟨w, hw⟩) else η (g, z₀)) (z₀ : ℂ) ∧
      ∃ c : ℂ × carayolTangentSpace F → ℂ, (∀ᶠ w : ℂ in nhds (z₀ : ℂ), ∀ u : carayolTangentSpace F, IsUnit (c (w, u))) ∧
        ∀ (u₀ : carayolTangentSpace F) (t : C.J), AnalyticAt ℂ (fun p : ℂ × carayolTangentSpace F ↦
          if hw : 0 < p.1.im then c p * C.fiberCoords (g, ⟨p.1, hw⟩) p.2 t else 0) ((z₀ : ℂ), u₀) := by
    have heT_compat (z₁ z₂ : UpperHalfPlane) (a : carayolAlg D (cmCompositum F d))
        (ha₁ : carayolBetaPeriodMap (fOf g) z₁ a ∈ (B (g, z₁)).dualLattice) (ha₂ : carayolBetaPeriodMap (fOf g) z₂ a ∈ (B (g, z₂)).dualLattice) :
        eT (g, z₁) (QuotientAddGroup.mk ⟨_, ha₁⟩) = eT (g, z₂) (QuotientAddGroup.mk ⟨_, ha₂⟩) := by
      have ha : a ∈ carayolFrameDualLat 𝒪 d P_pel.α Q b N₁ (fOf g) := (hDual_iff (g, z₁) a).mp ha₁
      rw [heT_apply (g, z₁) ⟨a, ha⟩ ha₁, heT_apply (g, z₂) ⟨a, ha⟩ ha₂]
    obtain ⟨c, hc_unit, hc_an⟩ := exists_analytic_carayolThetaCoord hindef 𝒪 d P_pel hP_0 hP_ram hP_unit hN₁_pos hN₁_pair
      (fOf g) (fun z ↦ B (g, z)) (fun z u v ↦ hB (g, z) u v) (fun z ↦ Fcm (g, z)) (fun z c u ↦ hFcm (g, z) c u)
      (fun z ↦ hact (g, z)) (fun z ↦ hodd (g, z)) (fun z ↦ eT (g, z)) heT_compat Lg (fun z ↦ hΛ_all (g, z))
      (fun z ↦ θ₀ (g, z)) (fun z ↦ ⟨hθ₀_mem (g, z), hθ₀_ne (g, z)⟩) z₀
    let γ_a (a : I) : ℂ → ℂ × carayolTangentSpace F := fun w ↦ (w, if hw : 0 < w.im then carayolBetaPeriodMap (fOf g) ⟨w, hw⟩ (y_g g a) else 0)
    refine ⟨holomorphicAt_carayol_base_uhp hP_emb hη_over hcoords (fun z ↦ (g, z)) z₀
      ⟨fun a w ↦ c (γ_a a w), fun a ↦ hc_unit.mono fun w hw ↦ hw _, fun a t ↦ ?_⟩, c, hc_unit, hc_an⟩
    let F_an : ℂ × carayolTangentSpace F → ℂ := fun p ↦ if hw : 0 < p.1.im then c p * C.fiberCoords (g, ⟨p.1, hw⟩) p.2 t else 0
    have hγ_an : AnalyticAt ℂ (γ_a a) (z₀ : ℂ) := analyticAt_id.prod (carayolBetaPeriodMap_analyticAt (fOf g) (y_g g a) z₀)
    have h_ev : (F_an ∘ γ_a a) =ᶠ[nhds (z₀ : ℂ)] fun w ↦ if hw : 0 < w.im then c (γ_a a w) * C.levelCoords (g, ⟨w, hw⟩) a t else 0 := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z₀.im_pos] with w hw
      dsimp only [F_an, γ_a, C, pt, Function.comp_apply]; simp only [hw, ↓reduceDIte]
    have hF_an' : AnalyticAt ℂ F_an (γ_a a (z₀ : ℂ)) := by
      have hz₀_im : 0 < (z₀ : ℂ).im := z₀.im_pos
      dsimp only [γ_a]; rw [dite_eq_left_of_eq_true (eq_true hz₀_im)]; exact hc_an (pt (g, z₀) a) t
    exact (hF_an'.comp hγ_an).congr h_ev
  let M_kill := Nat.card I; have hM_pos : 0 < M_kill := Nat.card_pos
  have hM_kill : ∀ y ∈ carayolBaseDualLat 𝒪 d P_pel.α Q b (r ^ i_cut * N₁), (M_kill : ℤ) • y ∈ carayolSelfDualFrameLat 𝒪 d P_pel.α Q b 1 := fun y hy ↦ by
    have hy' : y ∈ carayolLevelLat 𝒪 d P_pel.α Q b N₁ r i_cut := carayolBaseDualLat_r_pow_eq 𝒪 d P_pel.α Q b N₁ r i_cut ▸ hy
    obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard (QuotientAddGroup.mk ⟨y, hy'⟩ : I)
    have hk' : Nat.card I = addOrderOf (QuotientAddGroup.mk ⟨y, hy'⟩ : I) * k := hk
    have h0 : M_kill • (QuotientAddGroup.mk ⟨y, hy'⟩ : I) = 0 := by rw [show M_kill = Nat.card I from rfl, hk', mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0; rw [Nat.cast_smul_eq_nsmul ℤ]; exact h0
  obtain ⟨S, hS⟩ := finite_doubleCoset_carayolSimil hF2 hindef 𝒪 d (carayolCongruenceSimil_open_and_stab 𝒪 d P_pel.α Q b hM_pos).1
  have : Countable R := Subtype.countable; have : LocallyOfFiniteType M.hom := hM_proper.toLocallyOfFiniteType
  have hz_s : ∀ s : S, ∃ z_s : UpperHalfPlane, ∀ z' : UpperHalfPlane, η (s.1, z_s) (IsLocalRing.closedPoint ℂ) ⤳ η (s.1, z') (IsLocalRing.closedPoint ℂ) := fun s ↦ by
    have hI_im : 0 < Complex.I.im := by rw [Complex.I_im]; exact zero_lt_one
    let φ_s : ℂ → (Spec (CommRingCat.of ℂ) ⟶ M.left) := fun w ↦ if hw : 0 < w.im then η (s.1, ⟨w, hw⟩) else η (s.1, ⟨Complex.I, hI_im⟩)
    have hφ_s : ∀ w ∈ {w : ℂ | 0 < w.im}, New.HolomorphicAt φ_s w := fun w hw ↦ by
      intro U_s fn hfn h_lands; have hw' : 0 < w.im := hw
      have h_lands' : New.LandsIn (if h : 0 < w.im then η (s.1, ⟨w, h⟩) else η (s.1, ⟨w, hw'⟩)) U_s := by
        dsimp only [φ_s] at h_lands; rw [dite_eq_left_of_eq_true (eq_true hw')] at h_lands ⊢; exact h_lands
      have h_orig := (h_an s.1 ⟨w, hw'⟩).1 hfn h_lands'
      have h_open : ∀ᶠ w' : ℂ in nhds w, 0 < w'.im := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw'
      have h_first : ∀ᶠ w' : ℂ in nhds w, New.LandsIn (φ_s w') U_s := by
        filter_upwards [h_orig.1, h_open] with w' h1 h2
        dsimp only [φ_s] at h1 ⊢; rw [dite_eq_left_of_eq_true (eq_true h2)] at h1; rw [dite_eq_left_of_eq_true (eq_true h2)]; exact h1
      exact ⟨h_first, h_orig.2.congr (by filter_upwards [h_open] with w' h2; dsimp only [φ_s]; rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h2)])⟩
    obtain ⟨b_s, hb_im, hb_spec⟩ := New.Variety.exists_generic_member M.hom (φ := φ_s)
      (isOpen_lt continuous_const Complex.continuous_im) ((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, hI_im⟩) hφ_s
    exact ⟨⟨b_s, hb_im⟩, fun z' ↦ by
      have hb_im' : 0 < b_s.im := hb_im; have hz'_im : 0 < (z' : ℂ).im := z'.im_pos
      have hb' := hb_spec z'.1 z'.im_pos; dsimp only [φ_s] at hb'
      rw [dite_eq_left_of_eq_true (eq_true hb_im'), dite_eq_left_of_eq_true (eq_true hz'_im)] at hb'; exact hb'⟩
  choose z_s hz_s using hz_s; let ι := S; let j : ι → C.κ := fun s ↦ (s.1, z_s s)
  have h_dense : New.IsDenseFamily fun i : ι ↦ η (j i) := h_sep.2.of_specializes fun ⟨g, z'⟩ ↦ by
    obtain ⟨γ, hγ, s, hs, k, hk, hg⟩ := hS g
    have hγ_inv : γ⁻¹ ∈ carayolSimilRatPos D d := (carayolSimilRatPos D d).inv_mem hγ
    have hk_inv : k⁻¹ ∈ carayolCongruenceSimil 𝒪 d M_kill := (carayolCongruenceSimil 𝒪 d M_kill).inv_mem hk
    have hs_eq : s = ⟨Units.map (carayolDiagEmbE D (cmCompositum F d)).toMonoidHom γ⁻¹, diagEmbE_mem_carayolSimilAdelic hγ_inv⟩ * g * k⁻¹ := by
      have hγ_l : (⟨Units.map (carayolDiagEmbE D (cmCompositum F d)).toMonoidHom γ⁻¹, diagEmbE_mem_carayolSimilAdelic hγ_inv⟩ : carayolSimilAdelic D d) *
          ⟨Units.map (carayolDiagEmbE D (cmCompositum F d)).toMonoidHom γ, diagEmbE_mem_carayolSimilAdelic hγ⟩ = 1 := Subtype.ext (by simp [map_inv])
      rw [hg, mul_assoc _ (_ * k) k⁻¹, mul_assoc _ k k⁻¹, mul_inv_cancel k, mul_one, ← mul_assoc, hγ_l, one_mul]
    obtain ⟨z, Φ, hΦ_L, hΦ_B, hΦ_cm, hΦ_pt⟩ := carayol_levelCoords_simil_invariant hindef 𝒪 d P_pel g γ⁻¹ hγ_inv k⁻¹ M_kill hk_inv hM_kill z'
    rw [← hs_eq] at hΦ_L hΦ_pt
    have heT_eq (u) (hu₁ : u ∈ (B (g, z')).dualLattice) (hu₂ : Φ u ∈ (B (s, z)).dualLattice) :
        eT (s, z) (QuotientAddGroup.mk ⟨Φ u, hu₂⟩) = eT (g, z') (QuotientAddGroup.mk ⟨u, hu₁⟩) := by
      obtain ⟨t, ht_def⟩ : ∃ t, t = eT (g, z') (QuotientAddGroup.mk ⟨u, hu₁⟩) := ⟨_, rfl⟩
      let y₁ := ((eDual (fOf g)).symm (eDual_1 t)).out; let y₂ := ((eDual (fOf s)).symm (eDual_1 t)).out
      have hy₁_eq := (eT (g, z')).injective (show eT (g, z') (QuotientAddGroup.mk ⟨carayolBetaPeriodMap (fOf g) z' y₁.1, (hDual_iff (g, z') y₁.1).mpr y₁.2⟩) =
          eT (g, z') (QuotientAddGroup.mk ⟨u, hu₁⟩) by
        rw [heT_apply]; dsimp only [y₁]; rw [Submodule.Quotient.mk_out, (eDual (fOf g)).apply_symm_apply]; exact (eDual_1.symm_apply_apply t).trans ht_def)
      have hdiff₁ : carayolBetaPeriodMap (fOf g) z' y₁.1 - u ∈ LOf (g, z') := by
        have h_sub := QuotientAddGroup.eq.mp hy₁_eq; change -(carayolBetaPeriodMap (fOf g) z' y₁.1) + u ∈ LOf (g, z') at h_sub
        have h_neg := (LOf (g, z')).neg_mem h_sub; rwa [neg_add, neg_neg, ← sub_eq_add_neg] at h_neg
      have ht_in_lev : t.out.1 ∈ carayolBaseDualLat 𝒪 d P_pel.α Q b (r ^ i_cut * N₁) := fun a ha ↦ by
        obtain ⟨m, hm⟩ := t.out.2 a ha; exact ⟨(r ^ i_cut : ℤ) * m, by rw [Nat.cast_mul, mul_assoc, hm]; push_cast; ring⟩
      have hΦ_y := hΦ_pt t.out.1 ht_in_lev y₁.1 y₂.1 (heDual_adelic g t) (heDual_adelic s t)
      have hdiff₂ : Φ u - carayolBetaPeriodMap (fOf s) z y₂.1 ∈ LOf (s, z) := by
        have h1 : Φ (carayolBetaPeriodMap (fOf g) z' y₁.1) - Φ u ∈ LOf (s, z) := by rw [← map_sub]; exact (hΦ_L _).mp hdiff₁
        have h2 := (LOf (s, z)).sub_mem hΦ_y h1; rwa [sub_sub_sub_cancel_left] at h2
      trans eT (s, z) (QuotientAddGroup.mk ⟨carayolBetaPeriodMap (fOf s) z y₂.1, (hDual_iff (s, z) y₂.1).mpr y₂.2⟩)
      · exact congrArg (eT (s, z)) (QuotientAddGroup.eq.mpr (by
          change -(Φ u) + carayolBetaPeriodMap (fOf s) z y₂.1 ∈ LOf (s, z); rw [neg_add_eq_sub, ← neg_sub]; exact (LOf (s, z)).neg_mem hdiff₂))
      · rw [heT_apply]; dsimp only [y₂]; rw [Submodule.Quotient.mk_out, (eDual (fOf s)).apply_symm_apply]; exact (eDual_1.symm_apply_apply t).trans ht_def
    have hpt_eq (a : I) : Φ (pt (g, z') a) - pt (s, z) a ∈ LOf (s, z) :=
      hΦ_pt a.out.1 (by rw [carayolBaseDualLat_r_pow_eq]; exact a.out.2) _ _ (hy_g_adelic g a) (hy_g_adelic s a)
    have h_eta : η (g, z') = η (s, z) := carayol_eta_eq_of_simil hP_emb ((hη_over (g, z')).trans (hη_over (s, z)).symm) Φ
      (hact (g, z')) (hact (s, z)) (hodd (g, z')) (hodd (s, z)) ((Nat.card_congr (eT (g, z')).toEquiv).trans (Nat.card_congr (eT (s, z)).toEquiv).symm)
      (eT (g, z')) (eT (s, z)) (hΛ_all (g, z')) (hΛ_all (s, z)) (hβ_stab (g, z')) (hβ_stab (s, z))
      hΦ_L (fun u v ↦ by simpa [hB] using hΦ_B u v) (fun c u ↦ by simpa [hFcm] using hΦ_cm c u) heT_eq
      (hθ₀_mem (g, z')) (hθ₀_ne (g, z')) (hθ₀_mem (s, z)) (hθ₀_ne (s, z)) hpt_eq (hcoords (g, z')) (hcoords (s, z))
    exact ⟨⟨s, hs⟩, by simpa [j, h_eta] using hz_s ⟨s, hs⟩ z⟩
  have hpt (n : C.κ) (k : ℕ) (hk : k ≤ i_cut) (x : carayolTangentSpace F) (hx : r ^ k • x ∈ (B n).dualLattice) : ∃ a : I, pt n a - x ∈ LOf n := by
    have hx_i : r ^ i_cut • x ∈ (B n).dualLattice := by
      rw [show r ^ i_cut • x = r ^ (i_cut - k) • (r ^ k • x) by rw [← mul_smul, ← pow_add, Nat.sub_add_cancel hk]]; exact ((B n).dualLattice).nsmul_mem hx _
    obtain ⟨l, hl_dual, hl_eq⟩ := hDual_surj n (r ^ i_cut • x) hx_i; let y₀ := ((r ^ i_cut : ℕ) : ℚ)⁻¹ • l
    have hy₀_mem : ((r ^ i_cut : ℕ) : ℤ) • y₀ ∈ carayolFrameDualLat 𝒪 d P_pel.α Q b N₁ (fOf n.1) := by
      rw [show ((r ^ i_cut : ℕ) : ℤ) • y₀ = l from by
        dsimp only [y₀]; rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]; push_cast; rw [mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hr_pos.ne')), one_smul]]
      exact hl_dual
    have hΦ_y₀ : carayolBetaPeriodMap (fOf n.1) n.2 y₀ = x := by
      dsimp only [y₀]; rw [hΦ_qsmul n, hl_eq, ← IsScalarTower.algebraMap_smul ℝ ((r ^ i_cut : ℕ) : ℚ)⁻¹]; simp only [eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (pow_ne_zero _ hr_pos.ne')), one_smul]
    let a : I := (eI_g n.1).symm (Submodule.Quotient.mk (R := ℤ) (⟨y₀, hy₀_mem⟩ : L_lev (fOf n.1)))
    have hdiff : y_g n.1 a - y₀ ∈ carayolSelfDualFrameLat 𝒪 d P_pel.α Q b (fOf n.1).x := by
      have hq : eI_g n.1 a = Submodule.Quotient.mk (R := ℤ) (⟨y₀, hy₀_mem⟩ : L_lev (fOf n.1)) := (eI_g n.1).apply_symm_apply _
      have hq' : Submodule.Quotient.mk (R := ℤ) (eI_g n.1 a).out = eI_g n.1 a := Submodule.Quotient.mk_out _
      have h_eq := hq'.trans hq; rw [Submodule.Quotient.eq] at h_eq; exact h_eq
    exact ⟨a, by rw [show pt n a - x = carayolBetaPeriodMap (fOf n.1) n.2 (y_g n.1 a - y₀) by rw [hΦ_sub n, hΦ_y₀]]; exact (hL_iff n _).mpr hdiff⟩
  have hσ (n : C.κ) (k : ℕ) : Module.finrank ℂ ((r ^ k • B n).thetaSpace ((carayolRescaledAction (hact n) (hodd n)).multiplier ^ r ^ k)) = σ k :=
    carayol_rank_sigma hindef 𝒪 d P_pel hP_0 hP_ram hP_unit hr_pos hN₀_pos hN₀_pair fOf LOf hL_full (fun _ ↦ rfl) B hB Fcm hact hodd n k
  have hfib (n : C.κ) : New.Variety.ThetaNull.IsCutOutAt r i_cut σ P (η n) (Set.range (C.fiberCoords n)) :=
    carayol_isCutOutAt_complex hr1 (hcoords n) (hact n) (hodd n) (eT n).toEquiv (hΛ_all n) (hLr_all n)
      (hθ₀_mem n) (hθ₀_ne n) (hpt n) (hσ n) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hspec := carayol_allSpecializeTo_isCutOutAt hr1 j h_dense hη_over (fun _ ↦ rfl) hP_lin hcoords fun n ↦
    ⟨n.2, LOf n, hL_full n, B n, Fcm n, hact n, hodd n, (eT n).toEquiv, Lg.comap (eT n).toAddMonoidHom, θ₀ n, pt n,
      hFcm n, Nat.card_congr (eT n).toEquiv, hΛ_all n, hLr_all n, hθ₀_mem n, hθ₀_ne n, hpt n, hσ n, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  obtain ⟨A, N, e, hflat⟩ := exists_carayol_total_flatClosure C j h_dense hP_lin hr1 hdeg hfib hspec
  have hcompat : Nonempty (CarayolBaseAdelicCompat 𝒪 d P_pel.α Q b N₁ r i_cut fOf B eT pt) := by
    refine ⟨⟨hN₁_pair, y_g, fun _ _ ↦ rfl, hy_g_adelic, fun n x ↦ ?_⟩⟩
    obtain ⟨y0, hy_mem, hy⟩ := hDual_surj n x.1 x.2
    let y : L_frame (fOf n.1) := ⟨y0, hy_mem⟩
    refine ⟨y0, hy, ?_⟩; let t := eT n (QuotientAddGroup.mk x)
    have ht1 : eDual_1 t = QuotientAddGroup.mk ⟨carayolDiagEmbE D _ y0 * (fOf n.1).x.val, hDual_mem (fOf n.1) y⟩ := by
      have h1 : t = eDual_1.symm (eDual' (fOf n.1) (Submodule.Quotient.mk (R := ℤ) y)) := by
        simpa [t, y, hy] using heT_apply n y (hy.symm ▸ x.2)
      rw [h1, eDual_1.apply_symm_apply, hDual_spec' (fOf n.1) y]
    have ht2 := hDual1_spec t.out
    dsimp only [f1, carayolSignedFrameOne] at ht2
    rw [show (QuotientAddGroup.mk t.out : J) = t from QuotientAddGroup.out_eq' t] at ht2
    have hsub := QuotientAddGroup.eq.mp (ht1.symm.trans ht2)
    change -(carayolDiagEmbE D _ y0 * (fOf n.1).x.val) + carayolDiagEmbE D _ t.out.1 * 1 ∈ ℳ at hsub
    rw [mul_one] at hsub
    have hneg := ℳ.neg_mem hsub; rwa [neg_add, neg_neg, ← sub_eq_add_neg] at hneg
  exact ⟨N₀, i_cut, hw, C, rfl, rfl, rfl, M, hM_proper, hM_red, hM_proj, η, P, ι, inferInstance, j, A, N, e,
    hfinJ, Lg, hMod, B, Fcm, hact, hodd, eT, θ₀, pt, hN₀_pos, hQ₁, hoddJ, fun _ ↦ rfl, h_sep, hη_over,
    hP_lin, hP_emb, hcoords, h_dense, hz_s, hflat, hB, hFcm, heT_Fcm, heT_quat, hΛ_all, hLr_all,
    fun n ↦ ⟨hθ₀_mem n, hθ₀_ne n⟩, hpt_dual, hpt_zero, hpt_add, hpt_cm, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, h_an, hcompat⟩

end Lib.HilbertGalois.Carayol
