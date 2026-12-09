module

public import Lib.HilbertGalois.Carayol.CarayolComplexBFibre
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPt
public import Lib.HilbertGalois.Carayol.CarayolSimilCongruenceAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoAdelicTop
import Lib.HilbertGalois.Carayol.CarayolKugaSatoBaseArc
import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPtProps
import Lib.HilbertGalois.Carayol.CarayolKugaSatoTorusModel
import Lib.HilbertGalois.Carayol.CarayolLevelCoverOrbit
import Lib.Shimura.CongruenceRelation.KernelReduction

/-!
# Valuative-Arc Torsion Map

Char-`p`-safe arc-level torsion map `ψ_y : (B(𝔸_f) ⧸ ℳ) →+ y.groupScheme(V)` without
`φ : ResidueField V →+* ℂ`, plus `carayol_arc_torsion_cartier` and `carayol_arc_torsion_comp_isog`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule IsLocalRing
open MonoidalCategory CartesianMonoidalCategory UpperHalfPlane AddMonObj
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section ArcTorsionV

variable {D : QuatAlg F} {τ₀ : InfinitePlace F}
  {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
  [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
  {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
  {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
  {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
  {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
  {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
    (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
    carayolLieDet (F := F) α_lev ∉ w.asIdeal}

private lemma betaPeriodMap_rat_smul {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (f : CarayolSignedFrame d e₀) (z : UpperHalfPlane) (r : ℚ)
    (x : carayolAlg D (cmCompositum F d)) :
    carayolBetaPeriodMap f z (r • x) = (r : ℝ) • carayolBetaPeriodMap f z x := by
  have htw := carayolTangentMap_intertwines τ₀ (fun _ ↦ (-1 : ℝ)) (fun _ ↦ Or.inr rfl) z
  have hrx : r • x = (r : cmCompositum F d) • x := by
    rcases x with ⟨x0, x1, x2, x3⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [Rat.smul_def]
  have hsmul : (fun τ ↦ carayolRealEmb F d e₀ (r • x) τ * (carayolBetaRightMat f τ).val) =
      (r : ℝ) • (fun τ ↦ carayolRealEmb F d e₀ x τ * (carayolBetaRightMat f τ).val) := by
    have hre (τ : InfinitePlace F) : carayolRealEmb F d e₀ (r • x) τ = (r : ℂ) • carayolRealEmb F d e₀ x τ := by
      rw [hrx]
      have hre_coe (a : cmCompositum F d) : cmEmbAt F d τ ((r : cmCompositum F d) * a) = (r : ℂ) * cmEmbAt F d τ a := by
        rw [map_mul, map_ratCast]
      have h0 : ((r : cmCompositum F d) • x).re = (r : cmCompositum F d) * x.re := rfl
      have h1 : ((r : cmCompositum F d) • x).imI = (r : cmCompositum F d) * x.imI := rfl
      have h2 : ((r : cmCompositum F d) • x).imJ = (r : cmCompositum F d) * x.imJ := rfl
      have h3 : ((r : cmCompositum F d) • x).imK = (r : cmCompositum F d) * x.imK := rfl
      by_cases hτ : τ = τ₀
      · subst hτ
        simp only [carayolRealEmb, splitQuatToMat, ↓reduceIte, h0, h1, h2, h3, hre_coe, smul_add, smul_smul]
      · simp only [carayolRealEmb, hτ, ramQuatToMat, ↓reduceIte, h0, h1, h2, h3, hre_coe]
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    funext τ; rw [hre τ, smul_mul_assoc]; rfl
  ext τ i j
  change carayolTangentMap τ₀ (fun _ ↦ (-1 : ℝ)) z _ τ i j = _
  rw [hsmul, htw.2.2.2.1]; rfl

/-- **Char-`p`-safe valuative-arc torsion map** `ψ_y : (B(𝔸_f) ⧸ ℳ) →+ y.groupScheme(V)`,
requiring NO `φ : ResidueField V →+* ℂ`. -/
theorem carayol_arc_torsionMap_V (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    {V : ValuationSubring ℂ} (n_b : carayolSimilAdelic D d × UpperHalfPlane)
    (y : letI := pkg.hfinJ; letI := pkg.hModI
      CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of V)))
    (hy_gen : New.ValuativeArc.genericPt (O := V) ≫ y = L.G_Y.complexPts (L.hκ_Y.symm.mp n_b))
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w) :
    letI := pkg.hfinJ; letI := pkg.hModI
    let X_Y := L.toThetaFamily
    let N₁ := pkg.r ^ 2 * pkg.N₀
    let ℳ := carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b
    let e₀ := Classical.choice hindef.1
    let f_b := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n_b.1
    let x_gen := L.G_Y.complexPts (L.hκ_Y.symm.mp n_b)
    let hbc := carayolPullbackMapBC (X := X_Y) hy_gen
    let e_nb := (CarayolThetaObject.isGroupBaseChange (X := X_Y) x_gen).pointEquiv (T := 𝟙_ _)
    ∃ ψ_y : (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ) →+
        (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ CarayolThetaObject.groupScheme (X := X_Y) y),
      (∀ u q₀, carayolDiagEmbE D (cmCompositum F d) q₀ * f_b.x.val - u ∈ ℳ →
        hbc.pullSection (ψ_y (QuotientAddGroup.mk u)) =
          e_nb.symm (L.e_Y n_b (carayolBetaPeriodMap f_b n_b.2 q₀))) ∧
      Function.Injective ψ_y ∧
      (∀ (c : 𝓞 (cmCompositum F d)) (u : carayolAdelicAlg D (cmCompositum F d)),
        c • ψ_y (QuotientAddGroup.mk u) =
          ψ_y (QuotientAddGroup.mk (carayolCMInclAdelic D (cmCompositum F d)
            (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c : cmCompositum F d)) * u))) ∧
      (∀ (q : 𝒪.carrier) (u : carayolAdelicAlg D (cmCompositum F d)),
        ψ_y (QuotientAddGroup.mk u) ≫ CarayolThetaObject.quatAct (X := X_Y) y q =
          ψ_y (QuotientAddGroup.mk
            (carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F (cmCompositum F d)) q.val) * u))) ∧
      (∀ l : carayolLevelQuot 𝒪 d pkg.P_pel.α Q pkg.b N₁ pkg.r pkg.i_cut,
        ψ_y (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) l.out.1)) =
          CarayolThetaObject.levelPoints (X := X_Y) y (l, 0)) ∧
      (∀ j : Fin s, ψ_y (QuotientAddGroup.mk (a j)) =
        CarayolThetaObject.levelPoints (X := X_Y) y (0, Pi.single j 1)) ∧
      (∀ s_pt : New.specOver V ℂ ⟶ CarayolThetaObject.groupScheme (X := X_Y) y,
        IsOfFinAddOrder s_pt →
        ∃ u : carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ,
          toUnit (New.specOver V ℂ) ≫ ψ_y u = s_pt) := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  intro X_Y N₁ ℳ e₀ f_b x_gen hbc e_nb
  have hy_gen' : New.specMap (algebraMap V ℂ) ≫ y = x_gen := by rwa [← New.ValuativeArc.genericPt_eq]
  obtain ⟨mC, hmC⟩ := carayolLevelCover_torusModel_complex L n_b
  obtain ⟨m, hm⟩ := carayolTorusModel_pullback_arc (X := X_Y) hy_gen mC
  have hm_lat_eq : m.uniformisation.lattice = carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b f_b n_b.2 :=
    hm.1.trans hmC.2.1
  choose qApprox hqApprox using fun u : carayolAdelicAlg D (cmCompositum F d) ↦
    exists_carayol_adelic_approx 𝒪 d pkg.P_pel.α Q pkg.b f_b u
  have h_wellDef (u : carayolAdelicAlg D (cmCompositum F d)) (q : carayolAlg D (cmCompositum F d))
      (hq : carayolDiagEmbE D (cmCompositum F d) q * f_b.x.val - u ∈ ℳ) :
      m.uniformisation.expMap (carayolBetaPeriodMap f_b n_b.2 q) =
        m.uniformisation.expMap (carayolBetaPeriodMap f_b n_b.2 (qApprox u)) := by
    rw [← sub_eq_zero, ← map_sub, ← m.uniformisation.eq_zero_iff, hm_lat_eq]
    have hsub : q - qApprox u ∈ carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b f_b.x := by
      change carayolDiagEmbE D (cmCompositum F d) (q - qApprox u) * f_b.x.val ∈ ℳ
      have heq : carayolDiagEmbE D (cmCompositum F d) (q - qApprox u) * f_b.x.val =
          (carayolDiagEmbE D (cmCompositum F d) q * f_b.x.val - u) -
            (carayolDiagEmbE D (cmCompositum F d) (qApprox u) * f_b.x.val - u) :=
        carayolAdelicAlg_ext fun w ↦ by simp only [RingHom.map_sub, RingHom.map_mul]; rw [sub_mul]; abel
      rw [heq]; exact ℳ.sub_mem hq (hqApprox u)
    rw [show carayolBetaPeriodMap f_b n_b.2 q - carayolBetaPeriodMap f_b n_b.2 (qApprox u) =
      carayolBetaPeriodMap f_b n_b.2 (q - qApprox u) from
      by rw [sub_eq_iff_eq_add, ← carayolBetaPeriodMap_add, sub_add_cancel]]
    exact Submodule.subset_span ⟨q - qApprox u, hsub, rfl⟩
  let ψ_y_raw : carayolAdelicAlg D (cmCompositum F d) →+
      (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ CarayolThetaObject.groupScheme (X := X_Y) y) :=
    { toFun := fun u ↦ m.uniformisation.expMap (carayolBetaPeriodMap f_b n_b.2 (qApprox u))
      map_zero' := by
        have h0 : carayolDiagEmbE D (cmCompositum F d) 0 * f_b.x.val - 0 ∈ ℳ := by
          rw [map_zero, zero_mul, sub_zero]; exact ℳ.zero_mem
        rw [← h_wellDef 0 0 h0, carayolBetaPeriodMap_zero, map_zero]
      map_add' := fun u₁ u₂ ↦ by
        have hadd : carayolDiagEmbE D (cmCompositum F d) (qApprox u₁ + qApprox u₂) * f_b.x.val - (u₁ + u₂) ∈ ℳ := by
          have heq : carayolDiagEmbE D (cmCompositum F d) (qApprox u₁ + qApprox u₂) * f_b.x.val - (u₁ + u₂) =
              (carayolDiagEmbE D (cmCompositum F d) (qApprox u₁) * f_b.x.val - u₁) +
                (carayolDiagEmbE D (cmCompositum F d) (qApprox u₂) * f_b.x.val - u₂) :=
            carayolAdelicAlg_ext fun w ↦ by simp only [RingHom.map_sub, RingHom.map_add, RingHom.map_mul]; rw [add_mul]; abel
          rw [heq]; exact ℳ.add_mem (hqApprox u₁) (hqApprox u₂)
        rw [← h_wellDef (u₁ + u₂) (qApprox u₁ + qApprox u₂) hadd, carayolBetaPeriodMap_add, map_add] }
  let ψ_y : (carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ) →+
      (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ CarayolThetaObject.groupScheme (X := X_Y) y) :=
    QuotientAddGroup.lift ℳ ψ_y_raw fun u hu ↦ by
      have h0 : carayolDiagEmbE D (cmCompositum F d) 0 * f_b.x.val - u ∈ ℳ := by
        rw [map_zero, zero_mul, zero_sub]; exact ℳ.neg_mem hu
      exact (h_wellDef u 0 h0).symm.trans (by rw [carayolBetaPeriodMap_zero, map_zero])
  have hψ_y_eq (u) (q₀) (hq₀ : carayolDiagEmbE D (cmCompositum F d) q₀ * f_b.x.val - u ∈ ℳ) :
      ψ_y (QuotientAddGroup.mk u) = m.uniformisation.expMap (carayolBetaPeriodMap f_b n_b.2 q₀) :=
    (h_wellDef u q₀ hq₀).symm
  have h_inj_gen : Function.Injective hbc.pullSection :=
    (hbc.pointEquiv.symm.bijective.comp New.bijective_restrict_genericPt).1
  have hψ_y_inj : Function.Injective ψ_y := (injective_iff_map_eq_zero _).mpr fun q hq ↦
    QuotientAddGroup.induction_on q (fun u hu ↦ (QuotientAddGroup.eq_zero_iff u).mpr <| by
      let φ_p : carayolAlg D (cmCompositum F d) →ₗ[ℤ] carayolTangentSpace F :=
        AddMonoidHom.toIntLinearMap ⟨⟨carayolBetaPeriodMap f_b n_b.2, carayolBetaPeriodMap_zero _ _⟩,
          carayolBetaPeriodMap_add _ _⟩
      have hlat : φ_p (qApprox u) ∈ (carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b f_b.x).map φ_p := by
        rw [← show carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b f_b n_b.2 =
              (carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b f_b.x).map φ_p by
            rw [carayolBetaPeriodLattice, show carayolBetaPeriodMap f_b n_b.2 = φ_p from rfl,
              ← Submodule.map_span, Submodule.span_eq],
          ← hm_lat_eq, m.uniformisation.eq_zero_iff]
        exact hu
      obtain ⟨r, hr, hr_eq⟩ := Submodule.mem_map.mp hlat
      have hmem : carayolDiagEmbE D (cmCompositum F d) (qApprox u) * f_b.x.val ∈ ℳ :=
        (carayolBetaPeriodMap_injective hindef d f_b n_b.2 hr_eq) ▸ hr
      simpa using ℳ.sub_mem hmem (hqApprox u)) hq
  have h_pull_eq (u q₀) (hq₀ : carayolDiagEmbE D (cmCompositum F d) q₀ * f_b.x.val - u ∈ ℳ) :
      hbc.pullSection (ψ_y (QuotientAddGroup.mk u)) =
        e_nb.symm (L.e_Y n_b (carayolBetaPeriodMap f_b n_b.2 q₀)) := by
    rw [hψ_y_eq u q₀ hq₀, hm.2.1, hmC.1]; rfl
  have hψ_y_cm (c : 𝓞 (cmCompositum F d)) (u : carayolAdelicAlg D (cmCompositum F d)) :
      c • ψ_y (QuotientAddGroup.mk u) = ψ_y (QuotientAddGroup.mk (carayolCMInclAdelic D (cmCompositum F d)
        (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c : cmCompositum F d)) * u)) := by
    obtain ⟨q₀, hq₀⟩ := exists_carayol_adelic_approx 𝒪 d pkg.P_pel.α Q pkg.b f_b u
    have hq_c : carayolDiagEmbE D (cmCompositum F d) ((c : cmCompositum F d) • q₀) * f_b.x.val -
        carayolCMInclAdelic D (cmCompositum F d)
          (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c : cmCompositum F d)) * u ∈ ℳ := by
      have hsm : carayolDiagEmbE D (cmCompositum F d) ((c : cmCompositum F d) • q₀) =
          carayolCMInclAdelic D (cmCompositum F d)
            (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c : cmCompositum F d)) *
            carayolDiagEmbE D (cmCompositum F d) q₀ := by
        rw [Algebra.smul_def, RingHom.map_mul]
        exact congrArg (· * carayolDiagEmbE D _ q₀) (QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _))
      rw [show carayolDiagEmbE D _ ((c : cmCompositum F d) • q₀) * f_b.x.val - _ =
          carayolCMInclAdelic D _ (algebraMap _ _ (c : cmCompositum F d)) * (carayolDiagEmbE D _ q₀ * f_b.x.val - u) from by
        rw [hsm]; exact carayolAdelicAlg_ext fun w ↦ by simp only [RingHom.map_sub, RingHom.map_mul]; rw [mul_assoc, mul_sub]]
      exact carayolSelfDualAdelicLat_cmMul 𝒪 d pkg.P_pel.α Q pkg.b c hq₀
    apply h_inj_gen
    rw [LinearMap.map_smul, h_pull_eq u q₀ hq₀, h_pull_eq _ _ hq_c]
    exact (e_nb.symm.map_smul c (L.e_Y n_b _)).symm.trans <|
      congrArg e_nb.symm <| (L.e_Y_smul n_b c _).trans <| congrArg (L.e_Y n_b) (carayolBetaPeriodMap_cm_smul f_b n_b.2 c q₀)
  have hψ_y_quat (q : 𝒪.carrier) (u : carayolAdelicAlg D (cmCompositum F d)) :
      ψ_y (QuotientAddGroup.mk u) ≫ CarayolThetaObject.quatAct (X := X_Y) y q = ψ_y (QuotientAddGroup.mk
        (carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F (cmCompositum F d)) q.val) * u)) := by
    obtain ⟨q₀, hq₀⟩ := exists_carayol_adelic_approx 𝒪 d pkg.P_pel.α Q pkg.b f_b u
    have hq_r : carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F (cmCompositum F d)) q.val * q₀) *
        f_b.x.val - carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F (cmCompositum F d)) q.val) * u ∈ ℳ := by
      rw [show carayolDiagEmbE D _ (quatMap (algebraMap F _) q.val * q₀) * f_b.x.val - _ =
          carayolDiagEmbE D _ (quatMap (algebraMap F _) q.val) * (carayolDiagEmbE D _ q₀ * f_b.x.val - u) from
        carayolAdelicAlg_ext fun w ↦ by simp only [RingHom.map_sub, RingHom.map_mul]; rw [mul_assoc, mul_sub]]
      exact carayolSelfDualAdelicLat_left_mul_order 𝒪 pkg.P_pel.α_herm hα_unit (Subring.subset_closure (Or.inr ⟨q.1, q.2, rfl⟩)) hq₀
    apply h_inj_gen
    rw [show hbc.pullSection (ψ_y (QuotientAddGroup.mk u) ≫ y.quatAct q) =
        (carayol_isGroupBaseChange_pullbackMap (X := X_Y) hy_gen').pullSection (ψ_y (QuotientAddGroup.mk u) ≫ y.quatAct q) from rfl,
      carayol_pullSection_quatAct_gen (X := X_Y) hy_gen' q, h_pull_eq u q₀ hq₀, h_pull_eq _ _ hq_r]
    apply e_nb.injective
    refine (CarayolThetaObject.pointEquiv_quatAct (X := X_Y) _ q _).trans ?_
    refine (congrArg (· ≫ X_Y.quatAct q) (e_nb.apply_symm_apply (L.e_Y n_b _))).trans ?_
    refine Eq.trans ?_ (e_nb.apply_symm_apply _).symm
    apply L.h_gbc.pointEquiv.injective; apply Over.OverMorphism.ext
    have hqL : (X_Y.quatAct q).left ≫ L.toBaseAb.left = L.toBaseAb.left ≫ (pkg.X.quatAct q).left :=
      congrArg CommaMorphism.left (L.h_gbc.pointEquiv.apply_symm_apply (L.toBaseAb ≫ pkg.X.quatAct q))
    have h1 (v : carayolTangentSpace F) : ((L.e_Y n_b v).left ≫ (X_Y.quatAct q).left) ≫ L.toBaseAb.left =
        (pkg.e (pkg.hκ.symm.mp n_b) v).left ≫ (pkg.X.quatAct q).left :=
      ((Category.assoc _ _ _).trans (congrArg ((L.e_Y n_b _).left ≫ ·) hqL)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (pkg.X.quatAct q).left) (L.e_Y_toBaseAb n_b _)))
    have hq := congrArg CommaMorphism.left (pkg.he_quat (pkg.hκ.symm.mp n_b) q (carayolBetaPeriodMap f_b n_b.2 q₀))
    have hmp : pkg.hκ.mp (pkg.hκ.symm.mp n_b) = n_b := by
      exact (fun {α β : Type} (h : α = β) (b : β) ↦ (by subst h; rfl : h.mp (h.symm.mp b) = b)) pkg.hκ n_b
    rw [hmp] at hq
    exact (h1 _).trans (hq.trans <| (congrArg (fun v ↦ (pkg.e (pkg.hκ.symm.mp n_b) v).left)
      (carayolBetaPeriodMap_quat_mul hindef f_b n_b.2 (quatMap (algebraMap F (cmCompositum F d)) q.val) q₀)).trans
      (L.e_Y_toBaseAb n_b _).symm)
  have hψ_y_base (l : carayolLevelQuot 𝒪 d pkg.P_pel.α Q pkg.b N₁ pkg.r pkg.i_cut) :
      ψ_y (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) l.out.1)) =
        CarayolThetaObject.levelPoints (X := X_Y) y (l, 0) := by
    apply h_inj_gen
    rw [h_pull_eq _ (pkg.compat.y_g n_b.1 l) (pkg.compat.hy_g_adelic n_b.1 l),
      show hbc.pullSection (y.levelPoints (l, 0)) =
        (carayol_isGroupBaseChange_pullbackMap (X := X_Y) hy_gen').pullSection (y.levelPoints (l, 0)) from rfl,
      carayol_pullSection_levelPoints_gen (X := X_Y) hy_gen' (l, 0)]
    apply e_nb.injective
    refine (e_nb.apply_symm_apply _).trans (Eq.trans ?_ (e_nb.apply_symm_apply _).symm)
    apply L.h_gbc.pointEquiv.injective; apply Over.OverMorphism.ext
    change (L.e_Y n_b _).left ≫ L.toBaseAb.left = ((toUnit (Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n_b))) ≫ X_Y.levelPoints (l, 0)).left) ≫ L.toBaseAb.left
    rw [L.e_Y_toBaseAb, ← pkg.compat.hpt_eq n_b l]
    have h0 : X_Y.levelPoints (l, 0) = L.h_gbc.pullSection (pkg.X.levelPoints l) := by
      change L.h_gbc.pullSection (pkg.X.levelPoints l) + ∑ j : Fin s, (0 : 𝓞 _) • L.σ_extra j = _; simp
    rw [h0]
    change _ = (CommaMorphism.left (toUnit (Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n_b)))) ≫ (L.h_gbc.pullSection (pkg.X.levelPoints l)).left) ≫ L.toBaseAb.left
    rw [Category.assoc, L.h_gbc.pullSection_comp, ← Category.assoc]
    have hπ := L.hπ_pts n_b; simp only [eq_mp_eq_cast] at hπ
    simpa [← hπ] using (congrArg CommaMorphism.left (pkg.hσ l n_b)).symm
  have hψ_y_extra (j : Fin s) :
      ψ_y (QuotientAddGroup.mk (a j)) = CarayolThetaObject.levelPoints (X := X_Y) y (0, Pi.single j 1) := by
    apply h_inj_gen
    rw [h_pull_eq _ (L.y_extra n_b.1 j) (L.hy_extra n_b.1 j),
      show hbc.pullSection (y.levelPoints (0, Pi.single j 1)) =
        (carayol_isGroupBaseChange_pullbackMap (X := X_Y) hy_gen').pullSection (y.levelPoints (0, Pi.single j 1)) from rfl,
      carayol_pullSection_levelPoints_gen (X := X_Y) hy_gen' (0, Pi.single j 1)]
    apply e_nb.injective
    refine (e_nb.apply_symm_apply _).trans (Eq.trans ?_ (e_nb.apply_symm_apply _).symm)
    apply L.h_gbc.pointEquiv.injective; apply Over.OverMorphism.ext
    have h1 : X_Y.levelPoints (0, Pi.single j 1) = L.σ_extra j := by
      change L.h_gbc.pullSection (pkg.X.levelPoints 0) + ∑ i : Fin s, (Pi.single j (1 : 𝓞 _) : Fin s → 𝓞 _) i • L.σ_extra i = _
      simp [Pi.single_apply]
    change (L.e_Y n_b _).left ≫ L.toBaseAb.left =
      ((toUnit (Over.mk (L.G_Y.complexPts (L.hκ_Y.symm.mp n_b))) ≫ X_Y.levelPoints _).left) ≫ L.toBaseAb.left
    rw [h1, L.e_Y_toBaseAb]; exact (L.hσ_extra_pt j n_b).symm
  have hψ_y_surj (s_pt : New.specOver V ℂ ⟶ CarayolThetaObject.groupScheme (X := X_Y) y)
      (hs_ord : IsOfFinAddOrder s_pt) :
      ∃ u : carayolAdelicAlg D (cmCompositum F d) ⧸ ℳ, toUnit (New.specOver V ℂ) ≫ ψ_y u = s_pt := by
    let iso_gen : (Over.map New.ValuativeArc.genericPt).obj (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) ≅ New.specOver V ℂ :=
      Over.isoMk (Iso.refl _) (by simp [New.ValuativeArc.genericPt_eq, New.specOver])
    let s_C : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ CarayolThetaObject.groupScheme (X := X_Y) x_gen :=
      hbc.pointEquiv.symm (iso_gen.hom ≫ s_pt)
    have hs_C_ord : IsOfFinAddOrder s_C := by
      obtain ⟨k, hk_pos, hk⟩ := hs_ord.exists_nsmul_eq_zero
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk_pos, ?_⟩
      have h_nsmul (n : ℕ) : n • (iso_gen.hom ≫ s_pt) = iso_gen.hom ≫ (n • s_pt) := by
        induction n with
        | zero => simp [AddMonObj.comp_zero]
        | succ m ih => rw [succ_nsmul, ih, ← AddMonObj.comp_add, ← succ_nsmul]
      change k • hbc.pointEquiv.symm (iso_gen.hom ≫ s_pt) = 0
      rw [← map_nsmul, h_nsmul k, hk, AddMonObj.comp_zero, map_zero]
    obtain ⟨k, hk_pos, hk⟩ := hs_C_ord.exists_nsmul_eq_zero
    obtain ⟨v, hv⟩ := mC.uniformisation.surjective s_C
    have hk_lat : k • v ∈ carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b f_b n_b.2 := by
      rw [← hmC.2.1]; exact (mC.uniformisation.eq_zero_iff (k • v)).mpr (by rw [map_nsmul, hv, hk])
    let φ_p : carayolAlg D (cmCompositum F d) →ₗ[ℤ] carayolTangentSpace F :=
      AddMonoidHom.toIntLinearMap ⟨⟨carayolBetaPeriodMap f_b n_b.2, carayolBetaPeriodMap_zero _ _⟩,
        carayolBetaPeriodMap_add _ _⟩
    have hlat_map : carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b f_b n_b.2 =
        (carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b f_b.x).map φ_p := by
      rw [carayolBetaPeriodLattice, show carayolBetaPeriodMap f_b n_b.2 = φ_p from rfl,
        ← Submodule.map_span, Submodule.span_eq]
    rw [hlat_map] at hk_lat
    obtain ⟨q_num, _, hq_num⟩ := Submodule.mem_map.mp hk_lat
    let q : carayolAlg D (cmCompositum F d) := ((k : ℚ)⁻¹) • q_num
    have hq_eq : carayolBetaPeriodMap f_b n_b.2 q = v := by
      rw [betaPeriodMap_rat_smul, show carayolBetaPeriodMap f_b n_b.2 q_num = (k : ℝ) • v from hq_num.trans (Nat.cast_smul_eq_nsmul ℝ k v).symm,
        ← mul_smul, Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk_pos.ne'), one_smul]
    let u := carayolDiagEmbE D (cmCompositum F d) q * f_b.x.val
    refine ⟨QuotientAddGroup.mk u, ?_⟩
    have hu_eq : hbc.pullSection (ψ_y (QuotientAddGroup.mk u)) = s_C := by
      rw [h_pull_eq u q (by simp [u, ℳ.zero_mem]), hq_eq, ← hv, hmC.1]; rfl
    have hpt := congrArg hbc.pointEquiv hu_eq
    have hcomp : hbc.pointEquiv (hbc.pullSection (ψ_y (QuotientAddGroup.mk u))) =
        iso_gen.hom ≫ toUnit (New.specOver V ℂ) ≫ ψ_y (QuotientAddGroup.mk u) := by
      change hbc.pointEquiv (hbc.pointEquiv.symm (toUnit _ ≫ ψ_y (QuotientAddGroup.mk u))) = _
      rw [LinearEquiv.apply_symm_apply, ← Category.assoc]; congr 1
    rw [hcomp, LinearEquiv.apply_symm_apply] at hpt
    exact (Iso.cancel_iso_hom_left iso_gen _ _).mp hpt
  exact ⟨ψ_y, h_pull_eq, hψ_y_inj, hψ_y_cm, hψ_y_quat, hψ_y_base, hψ_y_extra, hψ_y_surj⟩

/-- Cartier kernel density deduced from `hψ_y_surj` (`New.Variety.ker_factors_of_points`). -/
theorem carayol_arc_torsion_cartier {V : Type} [CommRing V] [New.ValuativeArc V]
    {A : Over (Spec (CommRingCat.of V))} [New.IsAbelianScheme A] {M : Type}
    (torsionPt : M → (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ A))
    (h_surj : ∀ s : New.specOver V ℂ ⟶ A, IsOfFinAddOrder s → ∃ m : M, toUnit (New.specOver V ℂ) ≫ torsionPt m = s)
    {A' : Over (Spec (CommRingCat.of V))} [New.IsAbelianScheme A']
    (ψ : A ⟶ A') [New.IsIsogeny ψ] (φ : A ⟶ A) [New.IsAdditive φ]
    {Z : Scheme} {i : Z ⟶ A.left} [IsClosedImmersion i]
    (hm : ∀ m : M, torsionPt m ≫ ψ = 0 → ∃ l : Spec (CommRingCat.of V) ⟶ Z, l ≫ i = (torsionPt m ≫ φ).left)
    {W : Over (Spec (CommRingCat.of V))} (w : W ⟶ A) (hw : w ≫ ψ = 0) :
    ∃ l : W.left ⟶ Z, l ≫ i = (w ≫ φ).left := by
  refine New.Variety.ker_factors_of_points ψ φ.left (fun s hs_tors hs ↦ ?_) w hw
  obtain ⟨m, rfl⟩ := h_surj s hs_tors
  let iso_gen : (Over.map New.ValuativeArc.genericPt).obj (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) ≅ New.specOver V ℂ :=
    Over.isoMk (Iso.refl _) (by simp [New.ValuativeArc.genericPt_eq, New.specOver])
  have hm_ker : torsionPt m ≫ ψ = 0 := by
    apply New.bijective_restrict_genericPt.injective
    change toUnit ((Over.map New.ValuativeArc.genericPt).obj (𝟙_ _)) ≫ (torsionPt m ≫ ψ) = 0
    have htu : toUnit ((Over.map New.ValuativeArc.genericPt).obj (𝟙_ (Over (Spec (CommRingCat.of ℂ))))) =
        iso_gen.hom ≫ toUnit (New.specOver V ℂ) := Subsingleton.elim _ _
    rw [htu, Category.assoc, ← Category.assoc (toUnit _), hs, AddMonObj.comp_zero]
  obtain ⟨l₀, hl₀⟩ := hm m hm_ker
  refine ⟨New.ValuativeArc.genericPt ≫ l₀, ?_⟩
  rw [Category.assoc, hl₀, Over.comp_left, Over.comp_left, Over.toUnit_left, Category.assoc]
  congr 2; exact New.ValuativeArc.genericPt_eq

end ArcTorsionV

end Lib.HilbertGalois.Carayol
