module

public import Lib.HilbertGalois.Carayol.CarayolFiniteDenseAux1
import Lib.HilbertGalois.Carayol.CarayolThetaNullFamily
import Lib.PadicComparison.Descent.TestCategory
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import TauCeti.FieldTheory.Galois.Complex

/-! Helper lemmas for `CarayolFiniteDenseFamily` (part 2): period-map Riemann form / dual lattice,
`G'(ℚ)⁺`/`K'` invariance of base points `η`, and adelic pairing congruence. -/
@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField Complex Submodule UpperHalfPlane
open scoped NumberField ComplexOrder

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

lemma carayolBeta_riemannForm_and_dual {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (α : (carayolAlg D (cmCompositum F d))ˣ)
    (h0 : (((-1 : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ α.val)).PosDef)
    (hram : ∀ τ : InfinitePlace F, τ ≠ τ₀ → ((-1 : ℂ) • ramQuatToMat F d τ α.val).PosDef)
    (Q : Finset ℕ) (b : ℕ → ℤ) {N₁ : ℕ} (f : CarayolSignedFrame d e₀) (z : UpperHalfPlane)
    (B : New.ThetaTori.LatticeForm (carayolBetaPeriodLattice 𝒪 d α Q b f z))
    (hB : ∀ u v, B u v = carayolHermitianPair d e₀ α.val (fun _ ↦ -1) N₁ z u v)
    (Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F))
    (hFcm : ∀ c u, Fcm c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u)
    (hact : New.ThetaTori.IsHermitianAction (carayolBetaPeriodLattice 𝒪 d α Q b f z) B Fcm (carayolHalfInt F d)) :
    let Φ := carayolBetaPeriodMap f z
    (∀ a₁ a₂, Φ (a₁ - a₂) = Φ a₁ - Φ a₂) ∧
    (∀ (q : ℚ) (a), Φ (q • a) = q • Φ a) ∧
    (∀ a₁ a₂, B.riemannForm (Φ a₁) (Φ a₂) = (N₁ : ℝ) * (carayolBetaForm α f.β.val a₁ a₂ : ℝ)) ∧
    (∀ y, Φ y ∈ B.dualLattice ↔ y ∈ carayolFrameDualLat 𝒪 d α Q b N₁ f) ∧
    (∀ y, Φ y ∈ carayolBetaPeriodLattice 𝒪 d α Q b f z ↔ y ∈ carayolSelfDualFrameLat 𝒪 d α Q b f.x) ∧
    (∀ c y, Fcm c (Φ y) = Φ ((c : cmCompositum F d) • y)) ∧
    (∀ v ∈ B.dualLattice, ∃ y ∈ carayolFrameDualLat 𝒪 d α Q b N₁ f, Φ y = v) ∧
    ∃ ψ : (carayolFrameDualLat 𝒪 d α Q b N₁ f ⧸
        (carayolSelfDualFrameLat 𝒪 d α Q b f.x).comap (carayolFrameDualLat 𝒪 d α Q b N₁ f).subtype) ≃+
        CarayolDualTorsion B,
      ∀ (y : carayolFrameDualLat 𝒪 d α Q b N₁ f) (hy : Φ y.1 ∈ B.dualLattice),
        ψ (QuotientAddGroup.mk y) = QuotientAddGroup.mk ⟨Φ y.1, hy⟩ := by
  intro Φ
  classical
  let L := carayolBetaPeriodLattice 𝒪 d α Q b f z; let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1 := fun _ ↦ Or.inr rfl
  have htw := carayolTangentMap_intertwines τ₀ sgn hsgn z
  have hΦ_add (x y) : Φ (x + y) = Φ x + Φ y := by
    have hadd : (fun τ ↦ carayolRealEmb F d e₀ (x + y) τ * (carayolBetaRightMat f τ).val) =
        (fun τ ↦ carayolRealEmb F d e₀ x τ * (carayolBetaRightMat f τ).val) +
        (fun τ ↦ carayolRealEmb F d e₀ y τ * (carayolBetaRightMat f τ).val) := by
      funext τ; by_cases hτ : τ = τ₀
      · subst hτ; simp [carayolRealEmb, (splitQuatToMat_hom_and_trace d e₀).2.1, add_mul]
      · simp [carayolRealEmb, hτ, (ramQuatToMat_hom_and_trace d (hindef.2 τ hτ)).2.1, add_mul]
    change carayolTangentMap τ₀ sgn z _ = _; rw [hadd, htw.2.2.1]; rfl
  have hΦ_qsmul (q : ℚ) (x) : Φ (q • x) = q • Φ x := by
    have hq_smul : q • x = (q : cmCompositum F d) • x := by rcases x with ⟨_, _, _, _⟩; ext <;> simp [Rat.smul_def]
    have hsmul : (fun τ ↦ carayolRealEmb F d e₀ (q • x) τ * (carayolBetaRightMat f τ).val) =
        (q : ℝ) • (fun τ ↦ carayolRealEmb F d e₀ x τ * (carayolBetaRightMat f τ).val) := by
      funext τ; rw [hq_smul]
      have hcm : carayolRealEmb F d e₀ ((q : cmCompositum F d) • x) τ = cmEmbAt F d τ (q : cmCompositum F d) • carayolRealEmb F d e₀ x τ := by
        by_cases hτ : τ = τ₀
        · subst hτ; ext i j; simp [carayolRealEmb, splitQuatToMat, smul_eq_mul]; ring
        · ext i j; simp [carayolRealEmb, hτ, ramQuatToMat, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp <;> ring
      rw [hcm, map_ratCast]; ext i j; simp [Complex.real_smul]
    change carayolTangentMap τ₀ sgn z _ = q • Φ x
    rw [hsmul, htw.2.2.2.1]; exact IsScalarTower.algebraMap_smul ℝ q (Φ x)
  let Φ_lin : carayolAlg D (cmCompositum F d) →ₗ[ℚ] carayolTangentSpace F := { toFun := Φ, map_add' := hΦ_add, map_smul' := hΦ_qsmul }
  have hΦ_sub (a₁ a₂) : Φ (a₁ - a₂) = Φ a₁ - Φ a₂ := Φ_lin.map_sub a₁ a₂
  have hL_eq : L = (carayolSelfDualFrameLat 𝒪 d α Q b f.x).map (Φ_lin.restrictScalars ℤ) := by
    dsimp only [L, carayolBetaPeriodLattice]; rw [show carayolBetaPeriodMap f z = ⇑(Φ_lin.restrictScalars ℤ) from rfl, ← Submodule.map_span, Submodule.span_eq]
  have hriem (a₁ a₂) : B.riemannForm (Φ a₁) (Φ a₂) = (N₁ : ℝ) * (carayolBetaForm α f.β.val a₁ a₂ : ℝ) := by
    have hArch := carayolArchRiemann_pos_and_J_inv d e₀ α.val sgn hsgn
      (by simpa [sgn] using h0) (fun τ hτ ↦ by simpa [sgn] using hram τ hτ) z
    have hJsymm (X Y) : carayolArchRiemann d e₀ α.val Y (carayolJ τ₀ sgn z X) = carayolArchRiemann d e₀ α.val X (carayolJ τ₀ sgn z Y) := by
      calc _ = carayolArchRiemann d e₀ α.val (carayolJ τ₀ sgn z Y) (carayolJ τ₀ sgn z (carayolJ τ₀ sgn z X)) := (hArch.2.1 _ _).symm
        _ = carayolArchRiemann d e₀ α.val (carayolJ τ₀ sgn z Y) (-X) := by rw [(carayolJ_sq_and_left_mul τ₀ sgn hsgn z X 0).1]
        _ = -carayolArchRiemann d e₀ α.val (carayolJ τ₀ sgn z Y) X := by simp only [carayolArchRiemann, Pi.neg_apply, Matrix.conjTranspose_neg, mul_neg, neg_mul, Matrix.trace_neg, Complex.neg_re, Finset.sum_neg_distrib]; ring
        _ = carayolArchRiemann d e₀ α.val X (carayolJ τ₀ sgn z Y) := by rw [hArch.1, neg_neg]
    rw [New.riemannForm_def, hB, hB]; dsimp only [carayolHermitianPair]
    rw [hJsymm, hArch.1 (carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (Φ a₁ τ)))]
    have hid (a) : carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (Φ a τ)) = fun τ ↦ carayolRealEmb F d e₀ a τ * (carayolBetaRightMat f τ).val := htw.1 _
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.I_im, Complex.I_re, zero_mul, add_zero, zero_add]
    rw [hid, hid, carayolArchRiemann_betaPeriodMap hindef d α f a₁ a₂]; field_simp [Real.pi_ne_zero]; ring
  have hDual_iff (y) : Φ y ∈ B.dualLattice ↔ y ∈ carayolFrameDualLat 𝒪 d α Q b N₁ f := by
    constructor
    · intro hy a ha
      obtain ⟨m, hm⟩ := hy (Φ a) (by change Φ a ∈ L; rw [hL_eq]; exact Submodule.mem_map_of_mem ha)
      have hswap : B.riemannForm (Φ a) (Φ y) = ((-m : ℤ) : ℝ) := by rw [New.riemannForm_swap, hm]; push_cast; ring
      rw [hriem] at hswap; exact ⟨-m, by exact_mod_cast hswap⟩
    · intro hy l hl
      change l ∈ L at hl; rw [hL_eq] at hl; obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hl; obtain ⟨m, hm⟩ := hy a ha; refine ⟨-m, ?_⟩
      have hmR : (N₁ : ℝ) * (carayolBetaForm α f.β.val a y : ℝ) = (m : ℝ) := by exact_mod_cast hm
      change ((New.riemannForm B) (Φ y)) ((Φ_lin.restrictScalars ℤ) a) = ((-m : ℤ) : ℝ)
      rw [New.riemannForm_swap, show (Φ_lin.restrictScalars ℤ) a = Φ a from rfl, hriem, hmR]; push_cast; ring
  have hL_iff (y) : Φ y ∈ carayolBetaPeriodLattice 𝒪 d α Q b f z ↔ y ∈ carayolSelfDualFrameLat 𝒪 d α Q b f.x := by
    rw [show carayolBetaPeriodLattice 𝒪 d α Q b f z = L from rfl, hL_eq, Submodule.mem_map]
    exact ⟨fun ⟨a, ha, h⟩ ↦ carayolBetaPeriodMap_injective hindef d f z h ▸ ha, fun hy ↦ ⟨y, hy, rfl⟩⟩
  have hΦ_cm (c : 𝓞 (cmCompositum F d)) (y) : Fcm c (Φ y) = Φ ((c : cmCompositum F d) • y) := by
    have hcm (τ' : InfinitePlace F) : carayolRealEmb F d e₀ ((c : cmCompositum F d) • y) τ' =
        cmEmbAt F d τ' (c : cmCompositum F d) • carayolRealEmb F d e₀ y τ' := by
      have hsc (z₀ : cmCompositum F d) : (c • z₀ : cmCompositum F d) = (c : cmCompositum F d) * z₀ := Algebra.smul_def c z₀
      by_cases hτ : τ' = τ₀
      · subst hτ; ext a b; simp [carayolRealEmb, splitQuatToMat, smul_eq_mul, hsc]; ring
      · ext a b; simp [carayolRealEmb, hτ, ramQuatToMat, smul_eq_mul, hsc]; fin_cases a <;> fin_cases b <;> simp <;> ring
    ext τ i j; rw [hFcm]
    change carayolCMActionFun τ₀ sgn d z c (Φ y) τ i j = carayolTangentMap τ₀ sgn z _ τ i j
    rw [carayolCMActionFun, show (fun τ'' ↦ Matrix.of (Φ y τ'')) = carayolTangentMap τ₀ sgn z
      (fun τ' ↦ carayolRealEmb F d e₀ y τ' * (carayolBetaRightMat f τ').val) from rfl, htw.1]
    congr 2; funext τ'; rw [hcm τ', smul_mul_assoc]
  have hDual_surj : ∀ v ∈ B.dualLattice, ∃ y ∈ carayolFrameDualLat 𝒪 d α Q b N₁ f, Φ y = v := fun v hv ↦ by
    have _ : New.IsFullRankLattice (carayolBetaPeriodLattice 𝒪 d α Q b f z) := carayolBetaPeriodLattice_isFullRank hindef 𝒪 d α Q b f z
    have _ := hact.isAppellHumbert; have _ := New.isPosRiemann_of_re_pos hact.pos
    have _ : Finite (CarayolDualTorsion B) := hact.isAppellHumbert.finite_dualLattice_quotient
    obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard (QuotientAddGroup.mk ⟨v, hv⟩ : CarayolDualTorsion B)
    have hmemL : Nat.card (CarayolDualTorsion B) • v ∈ L := by
      have h0 : Nat.card (CarayolDualTorsion B) • (QuotientAddGroup.mk ⟨v, hv⟩ : CarayolDualTorsion B) = 0 := by rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
      rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
    rw [hL_eq] at hmemL; obtain ⟨a, _, ha⟩ := Submodule.mem_map.mp hmemL
    have hN_ne : (Nat.card (CarayolDualTorsion B) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    let y := (Nat.card (CarayolDualTorsion B) : ℚ)⁻¹ • a
    have hy_eq : Φ y = v := smul_right_injective _ hN_ne <| by
      change (Nat.card (CarayolDualTorsion B) : ℝ) • Φ y = (Nat.card (CarayolDualTorsion B) : ℝ) • v
      rw [hΦ_qsmul, show (Nat.card (CarayolDualTorsion B) : ℝ) • ((Nat.card (CarayolDualTorsion B) : ℚ)⁻¹ • Φ a) = Φ a by
        rw [← IsScalarTower.algebraMap_smul ℝ (Nat.card (CarayolDualTorsion B) : ℚ)⁻¹]; simp only [eq_ratCast, Rat.cast_inv, Rat.cast_natCast, smul_smul, mul_inv_cancel₀ hN_ne, one_smul]]
      rw [Nat.cast_smul_eq_nsmul]; exact ha
    exact ⟨y, (hDual_iff y).mp (hy_eq ▸ hv), hy_eq⟩
  let ψHom : carayolFrameDualLat 𝒪 d α Q b N₁ f →+ CarayolDualTorsion B :=
    { toFun y := QuotientAddGroup.mk ⟨Φ y.1, (hDual_iff y.1).mpr y.2⟩
      map_zero' := by change QuotientAddGroup.mk _ = (0 : CarayolDualTorsion B); rw [QuotientAddGroup.eq_zero_iff]; exact (hL_iff 0).mpr (Submodule.zero_mem _)
      map_add' y₁ y₂ := by
        change QuotientAddGroup.mk _ = QuotientAddGroup.mk _ + QuotientAddGroup.mk _
        rw [← QuotientAddGroup.mk_add]; exact congrArg QuotientAddGroup.mk (Subtype.ext (hΦ_add y₁.1 y₂.1)) }
  have hker : ψHom.ker = ((carayolSelfDualFrameLat 𝒪 d α Q b f.x).comap (carayolFrameDualLat 𝒪 d α Q b N₁ f).subtype).toAddSubgroup := by
    ext y; change (QuotientAddGroup.mk _ : CarayolDualTorsion B) = 0 ↔ _; rw [QuotientAddGroup.eq_zero_iff]; exact hL_iff y.1
  have hsurj : Function.Surjective ψHom := fun q ↦ QuotientAddGroup.induction_on q fun ⟨v, hv⟩ ↦
    let ⟨y, hy, hyv⟩ := hDual_surj v hv; ⟨⟨y, hy⟩, congrArg QuotientAddGroup.mk (Subtype.ext hyv)⟩
  exact ⟨hΦ_sub, hΦ_qsmul, hriem, hDual_iff, hL_iff, hΦ_cm, hDual_surj,
    (QuotientAddGroup.quotientAddEquivOfEq hker).symm.trans (QuotientAddGroup.quotientKerEquivOfSurjective ψHom hsurj), fun _ _ ↦ rfl⟩

omit [IsTotallyReal F] in
lemma carayol_eta_eq_of_simil {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {I J : Type} [Fintype I] [Fintype J] [AddCommGroup J]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    {M : Over (Spec (CommRingCat.of R))} {P : I → New.LineBundle M.left J} (hP_emb : (New.LineBundle.pi P).IsProjEmbedding M.hom)
    {η₁ η₂ : Spec (CommRingCat.of ℂ) ⟶ M.left} (h_over : η₁ ≫ M.hom = η₂ ≫ M.hom) (Φ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F)
    {L₁ L₂ : Submodule ℤ (carayolTangentSpace F)} [New.IsFullRankLattice L₁] [New.IsFullRankLattice L₂]
    {B₁ : New.ThetaTori.LatticeForm L₁} {B₂ : New.ThetaTori.LatticeForm L₂}
    {Fcm₁ Fcm₂ : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hact₁ : New.ThetaTori.IsHermitianAction L₁ B₁ Fcm₁ (carayolHalfInt F d)) (hact₂ : New.ThetaTori.IsHermitianAction L₂ B₂ Fcm₂ (carayolHalfInt F d))
    (hodd₁ : Odd (Nat.card (CarayolDualTorsion B₁))) (hodd₂ : Odd (Nat.card (CarayolDualTorsion B₂)))
    (hcard_eq : Nat.card (CarayolDualTorsion B₁) = Nat.card (CarayolDualTorsion B₂)) (eT₁ : CarayolDualTorsion B₁ ≃+ J) (eT₂ : CarayolDualTorsion B₂ ≃+ J)
    {Lg : AddSubgroup J}
    (hΛ₁ : ∀ x : B₁.dualLattice, QuotientAddGroup.mk x ∈ Lg.comap eT₁.toAddMonoidHom ↔ ∀ y : B₁.dualLattice, QuotientAddGroup.mk y ∈ Lg.comap eT₁.toAddMonoidHom → B₁.riemannPhase x y = 1)
    (hΛ₂ : ∀ x : B₂.dualLattice, QuotientAddGroup.mk x ∈ Lg.comap eT₂.toAddMonoidHom ↔ ∀ y : B₂.dualLattice, QuotientAddGroup.mk y ∈ Lg.comap eT₂.toAddMonoidHom → B₂.riemannPhase x y = 1)
    (hβ₁ : ∀ l ∈ lagrangianLattice B₁ (Lg.comap eT₁.toAddMonoidHom), Fcm₁ (carayolRescaledBeta B₁ (carayolHalfInt F d)) l ∈ lagrangianLattice B₁ (Lg.comap eT₁.toAddMonoidHom))
    (hβ₂ : ∀ l ∈ lagrangianLattice B₂ (Lg.comap eT₂.toAddMonoidHom), Fcm₂ (carayolRescaledBeta B₂ (carayolHalfInt F d)) l ∈ lagrangianLattice B₂ (Lg.comap eT₂.toAddMonoidHom))
    (hΦ_L : ∀ u, u ∈ L₁ ↔ Φ u ∈ L₂) (hΦ_B : ∀ u v, B₂ (Φ u) (Φ v) = B₁ u v) (hΦ_F : ∀ c u, Φ (Fcm₁ c u) = Fcm₂ c (Φ u))
    (heT_eq : ∀ u (hu₁ : u ∈ B₁.dualLattice) (hu₂ : Φ u ∈ B₂.dualLattice), eT₂ (QuotientAddGroup.mk ⟨Φ u, hu₂⟩) = eT₁ (QuotientAddGroup.mk ⟨u, hu₁⟩))
    {θ₀₁ θ₀₂ : carayolTangentSpace F → ℂ}
    (hθ₀₁ : θ₀₁ ∈ B₁.thetaSpace (L := lagrangianLattice B₁ (Lg.comap eT₁.toAddMonoidHom)) (carayolRescaledAction hact₁ hodd₁).multiplier) (hθ₀₁_ne : θ₀₁ ≠ 0)
    (hθ₀₂ : θ₀₂ ∈ B₂.thetaSpace (L := lagrangianLattice B₂ (Lg.comap eT₂.toAddMonoidHom)) (carayolRescaledAction hact₂ hodd₂).multiplier) (hθ₀₂_ne : θ₀₂ ≠ 0)
    {pt₁ pt₂ : I → carayolTangentSpace F} (hpt_eq : ∀ a : I, Φ (pt₁ a) - pt₂ a ∈ L₂)
    (hcoords₁ : ∀ a : I, (P a).IsHomogeneousCoords η₁ (fun t ↦ carayolThetaCoord (carayolRescaledAction hact₁ hodd₁) θ₀₁ (eT₁.symm t) (pt₁ a)))
    (hcoords₂ : ∀ a : I, (P a).IsHomogeneousCoords η₂ (fun t ↦ carayolThetaCoord (carayolRescaledAction hact₂ hodd₂) θ₀₂ (eT₂.symm t) (pt₂ a))) :
    η₁ = η₂ := by
  let h₁ := carayolRescaledAction hact₁ hodd₁; let h₂ := carayolRescaledAction hact₂ hodd₂
  have hβ_eq : carayolRescaledBeta B₁ (carayolHalfInt F d) = carayolRescaledBeta B₂ (carayolHalfInt F d) := by simp only [carayolRescaledBeta, hcard_eq]
  have hDual (u) : u ∈ B₁.dualLattice ↔ Φ u ∈ B₂.dualLattice := ⟨fun hu l hl ↦ by
    obtain ⟨m, hm⟩ := hu (Φ.symm l) ((hΦ_L _).mpr (by simpa using hl)); refine ⟨m, ?_⟩
    rw [← Φ.apply_symm_apply l, New.riemannForm_def, hΦ_B, hΦ_B]; exact hm,
    fun hu l hl ↦ by obtain ⟨m, hm⟩ := hu (Φ l) ((hΦ_L l).mp hl); refine ⟨m, ?_⟩; simpa [New.riemannForm_def, hΦ_B] using hm⟩
  have hΦ_lag (u) : u ∈ lagrangianLattice B₁ (Lg.comap eT₁.toAddMonoidHom) ↔ Φ u ∈ lagrangianLattice B₂ (Lg.comap eT₂.toAddMonoidHom) := by
    have mem_lag {L₀ : Submodule ℤ (carayolTangentSpace F)} [New.IsFullRankLattice L₀]
        {B₀ : New.ThetaTori.LatticeForm L₀} {eT₀ : CarayolDualTorsion B₀ ≃+ J} (w : carayolTangentSpace F) :
        w ∈ lagrangianLattice B₀ (Lg.comap eT₀.toAddMonoidHom) ↔
          ∃ hw : w ∈ B₀.dualLattice, eT₀ (QuotientAddGroup.mk ⟨w, hw⟩) ∈ Lg := by
      simp only [lagrangianLattice, Submodule.mem_map, Submodule.coe_subtype]
      exact ⟨fun ⟨x, hx, hxu⟩ ↦ ⟨hxu ▸ x.prop, by subst hxu; exact hx⟩, fun ⟨hw, hx⟩ ↦ ⟨⟨w, hw⟩, hx, rfl⟩⟩
    rw [mem_lag, mem_lag]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨(hDual u).mp hx, by rwa [heT_eq u hx _]⟩,
      fun ⟨hy, h⟩ ↦ ⟨(hDual u).mpr hy, by rwa [← heT_eq u ((hDual u).mpr hy) hy]⟩⟩
  have h₁' : New.ThetaTori.IsHermitianAction L₁ B₁ Fcm₁ (carayolRescaledBeta B₂ (carayolHalfInt F d)) := hβ_eq ▸ h₁
  obtain ⟨c₀, hc₀, hc₀_eq⟩ := carayolLagrangianTheta_iso_proportional h₁' h₂ hΛ₁ hΛ₂ (hβ_eq ▸ hβ₁) hβ₂ Φ hΦ_lag hΦ_B hΦ_F
    (by simpa [hβ_eq] using hθ₀₁) hθ₀₁_ne hθ₀₂ hθ₀₂_ne
  have hθ_coord (t : J) (u : carayolTangentSpace F) :
      carayolThetaCoord h₂ θ₀₂ (eT₂.symm t) (Φ u) = c₀ * carayolThetaCoord h₁ θ₀₁ (eT₁.symm t) u := by
    let t₁ := eT₁.symm t; let t₂ := eT₂.symm t
    have ht₁_dual : Φ t₁.out.1 ∈ B₂.dualLattice := (hDual _).mp t₁.out.2
    have ht_eq : (QuotientAddGroup.mk ⟨Φ t₁.out.1, ht₁_dual⟩ : CarayolDualTorsion B₂) = QuotientAddGroup.mk t₂.out := by
      rw [QuotientAddGroup.out_eq']; exact eT₂.injective (by rw [heT_eq t₁.out.1 t₁.out.2 ht₁_dual]; simp [t₁, t₂])
    have hl_L₂ : (-t₂.out.1 + Φ t₁.out.1) ∈ L₂ := QuotientAddGroup.eq.mp ht_eq.symm
    have hL₂_le := (lagrangianLattice_isFullRank_and_selfDual h₂ hΛ₂).1
    have hl_lag : (Φ t₁.out.1 - t₂.out.1) ∈ lagrangianLattice B₂ (Lg.comap eT₂.toAddMonoidHom) :=
      hL₂_le (by simpa [sub_eq_add_neg, add_comm] using hl_L₂)
    have h_norm_l : h₂.normShift (Φ t₁.out.1 - t₂.out.1) θ₀₂ = θ₀₂ :=
      (New.ThetaTori.mem_thetaSpace_iff_normalizedShift.mp hθ₀₂).2 _ hl_lag
    have h_comp := h₂.isAppellHumbert.normalizedShift_normalizedShift h₂.riemannForm_apply_beta_eq_sub (x := t₂.out.1) (y := Φ t₁.out.1 - t₂.out.1) (f := θ₀₂)
    have h_phase : B₂.riemannPhase (Fcm₂ (carayolRescaledBeta B₂ (carayolHalfInt F d)) t₂.out.1) (Φ t₁.out.1 - t₂.out.1) = 1 := by
      obtain ⟨m, hm⟩ := (carayol_map_mem_dualLattice h₂ _ t₂.out.2) _ (by simpa [sub_eq_add_neg, add_comm] using hl_L₂)
      have h1 : Real.fourierChar (B₂.riemannForm (Fcm₂ (carayolRescaledBeta B₂ (carayolHalfInt F d)) t₂.out.1) (Φ t₁.out.1 - t₂.out.1)) = 1 :=
        Real.fourierChar_eq_one_iff.mpr ⟨m, by simpa [sub_eq_add_neg, add_comm] using hm⟩
      rw [New.RealComplexForm.riemannPhase, h1]; rfl
    rw [h_norm_l, h_phase, one_smul, add_sub_cancel] at h_comp
    have h_mult : h₂.multiplier (Φ t₁.out.1) = h₁.multiplier t₁.out.1 := by
      simp only [New.ThetaTori.IsHermitianAction.multiplier, New.ThetaTori.canonicalMultiplier, New.riemannForm_def, ← hβ_eq, ← hΦ_F, hΦ_B]
    have h_shift_eq : h₂.normShift (Φ t₁.out.1) θ₀₂ (Φ u) = c₀ * carayolThetaCoord h₁ θ₀₁ t₁ u := by
      simp [carayolThetaCoord, New.ThetaTori.IsHermitianAction.normShift, New.ThetaTori.normalizedShift,
        New.thetaShift_apply, h_mult, hΦ_B, ← map_add, hc₀_eq]; ring
    simpa [carayolThetaCoord, ← h_comp] using h_shift_eq
  have h_coords_eq (a : I) : (P a).IsHomogeneousCoords η₁ (fun t ↦ carayolThetaCoord h₂ θ₀₂ (eT₂.symm t) (pt₂ a)) := by
    let l_a := pt₂ a - Φ (pt₁ a)
    have hl_a : l_a ∈ L₂ := L₂.neg_mem (hpt_eq a) |> fun h ↦ by simpa [l_a] using h
    let u_a : ℂ := h₂.multiplier l_a * Complex.exp (B₂ l_a (Φ (pt₁ a)) + B₂ l_a l_a / 2)
    have hu_a : u_a ≠ 0 := mul_ne_zero (h₂.isAppellHumbert.ne_zero hl_a) (Complex.exp_ne_zero _)
    have h_fn : (fun t ↦ carayolThetaCoord h₂ θ₀₂ (eT₂.symm t) (pt₂ a)) = (u_a * c₀) •
        (fun t ↦ carayolThetaCoord h₁ θ₀₁ (eT₁.symm t) (pt₁ a)) := funext fun t ↦ by
      have hmem := (carayolThetaCoord_mem_and_span h₂ hΛ₂ hθ₀₂ hθ₀₂_ne).1 (eT₂.symm t)
      have h_app := New.apply_add_of_mem_thetaSpace hmem hl_a (Φ (pt₁ a))
      rw [show Φ (pt₁ a) + l_a = pt₂ a by dsimp only [l_a]; abel] at h_app
      rw [h_app, hθ_coord t (pt₁ a)]
      simp [u_a, mul_assoc]
    rw [h_fn]; exact (hcoords₁ a).smul (mul_ne_zero hu_a hc₀).isUnit
  exact hP_emb.eq_of_isHomogeneousCoords h_over
    (New.LineBundle.IsHomogeneousCoords.pi h_coords_eq) (New.LineBundle.IsHomogeneousCoords.pi hcoords₂)
    ((New.LineBundle.pi P).exists_landsIn η₁)

lemma carayolAdelicPairing_congr_mod {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {α : (carayolAlg D (cmCompositum F d))ˣ}
    (hα_herm : carayolStar α.val = α.val) {Q : Finset ℕ} {b : ℕ → ℤ} {N₁ : ℕ}
    {u₁ v₁ u₂ v₂ : carayolAdelicAlg D (cmCompositum F d)}
    (_hu₁ : u₁ ∈ carayolAdelicDualLat' 𝒪 d α Q b N₁ 1) (hv₁ : v₁ ∈ carayolAdelicDualLat' 𝒪 d α Q b N₁ 1)
    (hu₂ : u₂ ∈ carayolAdelicDualLat' 𝒪 d α Q b N₁ 1) (_hv₂ : v₂ ∈ carayolAdelicDualLat' 𝒪 d α Q b N₁ 1)
    (h₁ : u₁ - v₁ ∈ carayolSelfDualAdelicLat 𝒪 d α Q b)
    (h₂ : u₂ - v₂ ∈ carayolSelfDualAdelicLat 𝒪 d α Q b) :
    carayolAdelicPairing α u₁ (N₁ • u₂) = carayolAdelicPairing α v₁ (N₁ • v₂) := by
  have hL (x y w : carayolAdelicAlg D (cmCompositum F d)) :
      carayolAdelicPairing α (x + y) w = carayolAdelicPairing α x w * carayolAdelicPairing α y w := by
    rw [carayolAdelicPairing_skew hα_herm, carayolAdelicPairing_add_right, mul_inv,
      ← carayolAdelicPairing_skew hα_herm, ← carayolAdelicPairing_skew hα_herm]
  have hns (x y : carayolAdelicAlg D (cmCompositum F d)) :
      carayolAdelicPairing α (N₁ • x) y = carayolAdelicPairing α x (N₁ • y) := by
    have hsn (z : carayolAdelicAlg D (cmCompositum F d)) : carayolStarAdelic (N₁ • z) = N₁ • carayolStarAdelic z := by
      rcases z with ⟨_, _, _, _⟩; ext <;> simp [carayolStarAdelic, nsmul_eq_mul]
    simp only [carayolAdelicPairing, hsn, smul_mul_assoc, mul_smul_comm]
  have h1 : carayolAdelicPairing α (u₁ - v₁) (N₁ • u₂) = 1 := by
    have h := hu₂ (u₁ - v₁) h₁; rw [Nat.cast_one, one_zsmul] at h; exact h
  have h2 : carayolAdelicPairing α (u₂ - v₂) (N₁ • v₁) = 1 := by
    have h := hv₁ (u₂ - v₂) h₂; rw [Nat.cast_one, one_zsmul] at h; exact h
  have h_left : carayolAdelicPairing α u₁ (N₁ • u₂) = carayolAdelicPairing α v₁ (N₁ • u₂) := by
    rw [← sub_add_cancel u₁ v₁, hL, h1, one_mul]
  have h_right : carayolAdelicPairing α v₁ (N₁ • u₂) = carayolAdelicPairing α v₁ (N₁ • v₂) := by
    rw [← sub_add_cancel u₂ v₂, smul_add, carayolAdelicPairing_add_right,
      carayolAdelicPairing_skew hα_herm, hns, h2, inv_one, one_mul]
  exact h_left.trans h_right


end Lib.HilbertGalois.Carayol
