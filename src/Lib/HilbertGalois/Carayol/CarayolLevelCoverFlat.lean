module

public import Lib.HilbertGalois.Carayol.CarayolFiniteDenseAux1
public import Lib.HilbertGalois.Carayol.CarayolFlatClosure
public import Lib.HilbertGalois.Carayol.CarayolGoodLocalization
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
import Lib.HilbertGalois.Carayol.CarayolAbelianExt
import Lib.HilbertGalois.Carayol.CarayolConcreteThetaFamily
import Lib.HilbertGalois.Carayol.CarayolFiniteDenseFamily
import Lib.HilbertGalois.Carayol.CarayolQuatActDescent
import Lib.HilbertGalois.Carayol.CarayolQuatRiemann
import Lib.HilbertGalois.Carayol.CarayolUnitAlpha

/-!
# Blocker B (Part 2b-i): Concrete Flat Theta-Family Package `CarayolConcreteFlatPkg`

Bundles the flat closure, the `CarayolThetaFamily` on it and its complex uniformisation data, for
prescribed split roots `b` at `Q`, as one structure. It exposes
`(P_lb, pt, compat, hN₀_pos, hB, hFcm, hcoords, hσ)` needed by Blocker B level covers without any
nested existential backtracking, and records that the PEL element `α` is a local unit at the
primes dividing `Q` (`hP_unit`).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing
open MonoidalCategory CartesianMonoidalCategory
open scoped NumberField ComplexOrder Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma isProjEmbedding_pi_change_fintype {S B : Scheme} {f : S ⟶ B} {I J : Type}
    (P : I → New.LineBundle S J) (ft₁ ft₂ : Fintype I)
    (h : (@New.LineBundle.pi _ _ ft₁ (fun _ ↦ J) P (@Finset.univ I ft₁)).IsProjEmbedding f) :
    (@New.LineBundle.pi _ _ ft₂ (fun _ ↦ J) P (@Finset.univ I ft₂)).IsProjEmbedding f := by
  cases Subsingleton.elim ft₁ ft₂; exact h

/-- Structured flat-closure + `CarayolThetaFamily` + `CarayolBaseAdelicCompat` package. -/
structure CarayolConcreteFlatPkg {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ)
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (Q : Finset ℕ) (b : ℕ → ℤ) (S_bad : Finset (New.FinPlace F)) where
  P_pel : CarayolPELDatum F D τ₀ (cmCompositum F d)
  N₀ : ℕ
  r : ℕ
  i_cut : ℕ
  hN₀_pos : 0 < N₀
  hr3 : 3 ≤ r
  hr_odd : Odd r
  hQr : ∀ q ∈ Q, ¬ q ∣ r
  hQJ : ∀ q ∈ Q, ¬ q ∣ Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))
  hw : ∃ w, CarayolGoodPlace D d S_bad r
    (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) w
  FC : CarayolFlatClosureDatum F (cmCompositum F d)
    (carayolGoodLocRing D d S_bad r
      (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) hw)
  hκ : FC.PtIdx = (carayolSimilAdelic D d × UpperHalfPlane)
  hfinJ : Finite (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))
  hfinI : Finite (carayolLevelQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut)
  Lg : AddSubgroup (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))
  hModI : Module (𝓞 (cmCompositum F d)) (carayolLevelQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut)
  X : letI := hfinJ; letI := hModI
    CarayolThetaFamily (F := F) 𝒪 d
      (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀)) Lg
      (carayolLevelQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut)
      (carayolDualToLevel 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut)
      FC.base.left (FC.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) _))
  hX_tot : X.total = FC.univAb
  P_lb : carayolLevelQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut →
    New.LineBundle FC.base.left (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))
  hP_emb : ∀ ftI : Fintype (carayolLevelQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut),
    (@New.LineBundle.pi _ _ ftI (fun _ ↦ carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))
      P_lb (@Finset.univ _ ftI)).IsProjEmbedding FC.base.hom
  ι : Type
  hι_fin : Finite ι
  j : ι → carayolSimilAdelic D d × UpperHalfPlane
  e : ∀ n : FC.PtIdx, carayolTangentSpace F →+ (Over.mk (FC.complexPts n) ⟶ X.total)
  B_f : ∀ n : carayolSimilAdelic D d × UpperHalfPlane,
    New.ThetaTori.LatticeForm (carayolBetaPeriodLattice 𝒪 d P_pel.α Q b
      (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n.1) n.2)
  Fcm : (carayolSimilAdelic D d × UpperHalfPlane) → 𝓞 (cmCompositum F d) →+*
    (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)
  hact : ∀ n, New.ThetaTori.IsHermitianAction _ (B_f n) (Fcm n) (carayolHalfInt F d)
  hodd : ∀ n, Odd (Nat.card (CarayolDualTorsion (B_f n)))
  eT : ∀ n, CarayolDualTorsion (B_f n) ≃+ carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀)
  θ₀ : (carayolSimilAdelic D d × UpperHalfPlane) → carayolTangentSpace F → ℂ
  pt : (carayolSimilAdelic D d × UpperHalfPlane) →
    carayolLevelQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut → carayolTangentSpace F
  compat : CarayolBaseAdelicCompat 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut
    (fun g ↦ carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g)
    B_f eT pt
  h_over : ∀ n, FC.complexPts n ≫ FC.base.hom =
    Spec.map (CommRingCat.ofHom ((cmEmbAt F d τ₀).comp (carayolGoodLocRing D d S_bad r
      (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀))) hw).val))
  h_dense : New.IsDenseFamily (fun i : ι ↦ FC.complexPts (hκ.symm.mp (j i)))
  h_spec_uhp : ∀ (i : ι) (z' : UpperHalfPlane),
    FC.complexPts (hκ.symm.mp (j i)) (closedPoint ℂ) ⤳
      FC.complexPts (hκ.symm.mp ((j i).1, z')) (closedPoint ℂ)
  hB : ∀ n u v, B_f n u v = carayolHermitianPair d e₀ P_pel.α.val (fun _ ↦ -1) (r ^ 2 * N₀) n.2 u v
  hFcm : ∀ n c u, Fcm n c u = carayolCMActionFun τ₀ (fun _ ↦ -1) d n.2 c u
  he_ker : ∀ n u, e n u = 0 ↔
    u ∈ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b
      (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) (hκ.mp n).1) (hκ.mp n).2
  he_fib : ∀ n, New.IsSeparatingFamily fun u : carayolTangentSpace F ↦
    (lift (e n u) (𝟙 (Over.mk (FC.complexPts n)))).left
  he_smul : ∀ n c u, c • e n u = e n (carayolCMActionFun τ₀ (fun _ ↦ -1) d (hκ.mp n).2 c u)
  he_quat : ∀ n q u, e n u ≫ X.quatAct q =
    e n (carayolQuatActionFun d e₀ (hκ.mp n).2
      (quatMap (algebraMap F (cmCompositum F d)) q.val) u)
  hΛ : ∀ n (x : (B_f n).dualLattice),
    QuotientAddGroup.mk x ∈ Lg.comap (eT n).toAddMonoidHom ↔
      ∀ y : (B_f n).dualLattice, QuotientAddGroup.mk y ∈ Lg.comap (eT n).toAddMonoidHom →
        (B_f n).riemannPhase x y = 1
  hθ₀ : ∀ n, θ₀ n ∈ (B_f n).thetaSpace
      (L := lagrangianLattice (B_f n) (Lg.comap (eT n).toAddMonoidHom))
      (carayolRescaledAction (hact n) (hodd n)).multiplier ∧ θ₀ n ≠ 0
  he_coords : ∀ n u, X.lineBundle.IsHomogeneousCoords (e n u).left fun t ↦
    carayolThetaCoord (carayolRescaledAction (hact (hκ.mp n)) (hodd (hκ.mp n)))
      (θ₀ (hκ.mp n)) ((eT (hκ.mp n)).symm t) u
  hcoords : ∀ n a, (P_lb a).IsHomogeneousCoords (FC.complexPts (hκ.symm.mp n)) fun t ↦
    carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) (pt n a)
  hσ : ∀ a n, toUnit (Over.mk (FC.complexPts (hκ.symm.mp n))) ≫ X.levelPoints a =
    e (hκ.symm.mp n) (pt n a)
  h_hol_raw : ∀ (g : carayolSimilAdelic D d) (z₀ : UpperHalfPlane),
    New.HolomorphicAt (fun w : ℂ ↦ if hw : 0 < w.im then FC.complexPts (hκ.symm.mp (g, ⟨w, hw⟩))
      else FC.complexPts (hκ.symm.mp (g, z₀))) (z₀ : ℂ) ∧
    ∃ c : ℂ × carayolTangentSpace F → ℂ,
      (∀ᶠ w : ℂ in nhds (z₀ : ℂ), ∀ u : carayolTangentSpace F, IsUnit (c (w, u))) ∧
      ∀ (u₀ : carayolTangentSpace F) (t : carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀)),
        AnalyticAt ℂ (fun p : ℂ × carayolTangentSpace F ↦
          if hw : 0 < p.1.im then c p * carayolThetaCoord (carayolRescaledAction
            (hact (g, ⟨p.1, hw⟩)) (hodd (g, ⟨p.1, hw⟩)))
            (θ₀ (g, ⟨p.1, hw⟩)) ((eT (g, ⟨p.1, hw⟩)).symm t) p.2 else 0) ((z₀ : ℂ), u₀)
  hP_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
    carayolEvalAtE D _ w (carayolDiagEmbE D _ P_pel.α.val) ∈ localCarayolOrder 𝒪 d w ∧
    carayolEvalAtE D _ w (carayolDiagEmbE D _ (P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w

/-- Concrete flat-closure + `CarayolThetaFamily` + `CarayolBaseAdelicCompat` producer. -/
theorem exists_carayol_concrete_flatPkg {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF2 : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder)
    (d : ℕ) [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (Q : Finset ℕ) (h2Q : 2 ∈ Q) (hQ : ∀ q ∈ Q, q.Prime ∧ New.chiK d q = 1)
    (b : ℕ → ℤ)
    (hb : ∀ q ∈ Q, ((q : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b q : 𝓞 _)) * (star (carayolHalfInt F d) - (b q : 𝓞 _))) ∧
      IsCoprime (carayolHalfInt F d - (b q : 𝓞 _)) (star (carayolHalfInt F d) - (b q : 𝓞 _)))
    (S_bad : Finset (New.FinPlace F))
    (hw_ex : ∀ r N_T : ℕ, 3 ≤ r → Odd r → (∀ q ∈ Q, ¬ q ∣ r) → (∀ q ∈ Q, ¬ q ∣ N_T) →
      ∃ w, CarayolGoodPlace D d S_bad r N_T w) :
    Nonempty (CarayolConcreteFlatPkg hindef 𝒪 d e₀ Q b S_bad) := by
  classical
  obtain ⟨P_pel, _, hP_0, hP_ram, hP_unit⟩ := exists_carayolPELDatum_unit_at_primes hindef 𝒪 d e₀ Q hQ
  obtain ⟨r, m_D, hr3, hr_odd, hQ_r, hm_pos, h_pad_one, h_pad_beta, h_pad_D⟩ :=
    exists_carayol_padding_rank_and_tuples hindef 𝒪 d P_pel Q (fun q hq ↦ (hQ q hq).1)
  obtain ⟨N₀, i_cut, hw, C, hJ, hI, hκ, M, hM_proper, hM_red, _, η, P, ι, hfin_ι, j, A, N, e,
      hfinJ, Lg, hMod, B_f, Fcm, hact, hodd, eT, θ₀, pt, hN₀_pos, hQ_J, hodd_J, hemb, hη_sep,
      hη_over, hP_lin, hP_emb, hcoords, hη_dense, hη_spec, hfc, hB_f, hFcm, heT_Fcm, heT_quat,
      hΛ, hL₀, hθ₀, hpt_incl, hpt_zero, hpt_add, hpt_E, hfib, hlev, hhol, ⟨hcompat⟩⟩ :=
    exists_carayol_finite_dense_and_flatClosure hF2 hindef 𝒪 d e₀ P_pel hP_0 hP_ram Q h2Q hQ b
      hb hP_unit S_bad hr3 hr_odd hQ_r (fun N_T hN_T ↦ hw_ex r N_T hr3 hr_odd hQ_r hN_T)
  rcases C with ⟨J', I', κ', emb, lc, lc_ne, fc, fc_ne⟩; dsimp at hJ hI hκ
  have hL_full (n : κ') : New.IsFullRankLattice (carayolBetaPeriodLattice 𝒪 d P_pel.α Q b
      (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) (hκ.mp n).1) (hκ.mp n).2) :=
    carayolBetaPeriodLattice_isFullRank hindef 𝒪 d P_pel.α Q b _ _
  subst hJ hI hκ
  let C : CarayolComplexPointData F d (carayolGoodLocRing D d S_bad r (Nat.card _) hw) :=
    ⟨_, _, _, emb, lc, lc_ne, fc, fc_ne⟩
  let _ := hfinJ; let _ := hMod; let incl := carayolDualToLevel 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut
  have hfinI : Finite (carayolLevelQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀) r i_cut) :=
    finite_carayolLevelQuot 𝒪 d (by omega) i_cut hfinJ
  obtain ⟨hR_noeth, _, hR_ded, _⟩ := carayolGoodLocRing_properties hw
  have _ : IsNoetherianRing (carayolGoodLocRing D d S_bad r (Nat.card _) hw) := hR_noeth
  have _ : IsDedekindDomain (carayolGoodLocRing D d S_bad r (Nat.card _) hw) := hR_ded
  have _ : IsLocallyNoetherian M.left := LocallyOfFiniteType.isLocallyNoetherian M.hom
  dsimp only at hfib hlev
  have hfc_eq : fc = fun n u t ↦ carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) u := by
    ext n u t; exact hfib n u t
  have hlc_eq : lc = fun n a t ↦ carayolThetaCoord (carayolRescaledAction (hact n) (hodd n)) (θ₀ n) ((eT n).symm t) (pt n a) := by
    ext n a t; rw [hlev, hfib]; rfl
  have h_index : ∀ (s : M.left) (a : _), ∃ o, CarayolIsNonvanishingIndex incl P s o ∧
      CarayolIsNonvanishingIndex incl P s (-o) ∧ CarayolIsNonvanishingIndex incl P s (a - o) := fun s a ↦ by
    obtain ⟨i, v, α, hα, hs_spec, hmax⟩ := exists_carayol_good_arc j hη_dense s
    obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp (fc_ne (j i) 0); rw [hfc_eq] at ht₀
    have _ := hL_full (j i)
    obtain ⟨o, ho⟩ := carayol_arc_peak_charts hr3 incl hP_lin hemb (hη_over (j i)) hα hmax (hFcm (j i))
      (hact (j i)) (hodd (j i)) (Nat.card_congr (eT (j i)).toEquiv) (eT (j i)) (hΛ (j i)) (hL₀ (j i))
      (hθ₀ (j i)).1 (hθ₀ (j i)).2 ⟨(eT (j i)).symm t₀, ht₀⟩ (hpt_incl (j i))
      (fun b' ↦ by simpa only [hlc_eq] using hcoords (j i) b') a
    have h_open {l k : _} (h_in : New.LandsIn (New.specMap (residue v.valuationSubring) ≫ α) ((P (incl l)).opens k)) :
        s ∈ (P (incl l)).opens k := by
      have h_cp : New.specMap (residue v.valuationSubring) (closedPoint _) = closedPoint v.valuationSubring := by
        apply PrimeSpectrum.ext; apply Ideal.ext; intro x
        change residue v.valuationSubring x ∈ maximalIdeal _ ↔ x ∈ maximalIdeal _
        simp [mem_maximalIdeal]
      exact hs_spec.mem_open ((P (incl l)).opens k).isOpen (h_cp ▸ h_in (x := closedPoint _) trivial)
    exact ⟨o, fun l k hlk ↦ h_open (ho l k (.inl hlk)), fun l k hlk ↦ h_open (ho l k (.inr (.inl hlk))),
      fun l k hlk ↦ h_open (ho l k (.inr (.inr hlk)))⟩
  have h_unit_J : IsUnit (Nat.card (carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀)) :
      carayolGoodLocRing D d S_bad r (Nat.card _) hw) := by
    let J₀ := carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀)
    have hmem : (Nat.card J₀ : 𝓞 (cmCompositum F d)) ∈ carayolGoodSubmonoid D d S_bad r (Nat.card J₀) := by
      simp only [carayolGoodSubmonoid, Submonoid.mem_iInf, Ideal.mem_primeCompl_iff]
      rintro w ⟨p, hp_pr, hp_w, _, _, hp_ndvd, _⟩ hc_w
      obtain ⟨u, v, huv⟩ := (Nat.prime_iff_prime_int.mp hp_pr).coprime_iff_not_dvd.mpr
        (Int.natCast_dvd_natCast.not.mpr hp_ndvd)
      have huvE : (u : 𝓞 (cmCompositum F d)) * p + (v : 𝓞 (cmCompositum F d)) * Nat.card J₀ = 1 := by exact_mod_cast huv
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
        (huvE ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hp_w) (w.asIdeal.mul_mem_left _ hc_w)))
    have _ : IsLocalization (carayolGoodSubmonoid D d S_bad r (Nat.card J₀))
        (carayolGoodLocRing D d S_bad r (Nat.card J₀) hw) :=
      Localization.subalgebra.isLocalization_subalgebra _ _ (carayolGoodSubmonoid_le_nzd hw)
    simpa using IsLocalization.map_units (carayolGoodLocRing D d S_bad r (Nat.card J₀) hw) ⟨_, hmem⟩
  obtain ⟨hAb, hModA, ε, σ, fD_scaled, he_eq, hClass, hSmooth, hN_pull, hσ, hε_ker, he_smul, hfD_scaled⟩ :=
    exists_carayol_abelianScheme_and_scaled_quatAct hindef 𝒪 d P_pel hP_unit hr3 hm_pos (i_cut := i_cut)
      (C := C) incl j hη_sep hη_over hη_dense h_unit_J hP_lin hcoords hfc h_index (fun n ↦ n.2)
      (fun n ↦ carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n.1) hB_f hFcm hact hodd
      eT heT_Fcm heT_quat hΛ hL₀ hθ₀ hpt_incl hpt_zero hpt_add hpt_E hfib hlev h_pad_one h_pad_beta h_pad_D
  have _ := hM_proper; have _ := hM_red; let _ := hAb; let _ := hModA
  have hemb_inj : Function.Injective emb := fun x y hxy ↦
    Subtype.ext <| (cmEmbAt F d τ₀).injective (by simpa [← hemb] using hxy)
  have _ : Flat M.hom := flat_carayol_base_over_dedekind hemb_inj hη_sep hη_over
  obtain ⟨hN_emb, _, he_coords, he_fib, _, he_sep⟩ := hfc; subst he_eq
  have hL_quat (q : 𝒪.carrier) (n : carayolSimilAdelic D d × UpperHalfPlane) (u : carayolTangentSpace F)
      (hu : u ∈ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b
        (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n.1) n.2) :
      carayolQuatActionFun d e₀ n.2 (quatMap (algebraMap F (cmCompositum F d)) q.val) u ∈
        carayolBetaPeriodLattice 𝒪 d P_pel.α Q b
          (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n.1) n.2 := by
    obtain ⟨FD, hFD, _, _, hFD_lat, _⟩ := carayolQuatActionFun_props hindef 𝒪 d P_pel hP_unit (r ^ 2 * N₀)
      (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n.1) n.2
      (quatMap (algebraMap F (cmCompositum F d)) q.val)
    rw [← hFD]; exact hFD_lat (Subring.subset_closure (Or.inr ⟨q.val, q.2, rfl⟩)) u hu
  have _ (n : C.κ) : New.IsFullRankLattice (carayolBetaPeriodLattice 𝒪 d P_pel.α Q b
      (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n.1) n.2) := hL_full n
  obtain ⟨quatAct, hquat_act, hquat_lin, hquat_add, hquat_mul, hquat_one, hquat_int⟩ :=
    exists_carayol_quatAct_descent hindef 𝒪 j hemb_inj hη_sep hη_over hη_dense hSmooth hN_emb hClass ε
      he_sep (fun n ↦ he_fib n) (fun n ↦ carayolBetaPeriodLattice 𝒪 d P_pel.α Q b
        (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) n.1) n.2)
      hε_ker (fun n ↦ n.2) hL_quat he_smul hm_pos fD_scaled hfD_scaled
  let X : CarayolThetaFamily (F := F) 𝒪 d _ Lg _ incl M.left
      (M.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) _)) :=
    { total := A, quatAct := quatAct, quatAct_linear := hquat_lin, quatAct_add := hquat_add,
      quatAct_mul := hquat_mul, quatAct_one := hquat_one, quatAct_int := hquat_int,
      lineBundle := N, embeds := hN_emb, levelPoints := σ, odd_card_H := hodd_J,
      theta_law := fun {B} _ _ t {T} _ _ q hq ↦ carayol_exists_isThetaStructure Lg incl hP_lin hη_sep hN_emb ε
        he_sep hact hodd eT hΛ (fun i ↦ (hθ₀ i).1) hpt_incl hpt_zero hσ
        (fun i u ↦ by simpa only [hfc_eq] using he_coords i u)
        (fun i a ↦ by simpa only [hlc_eq] using hcoords i a) h_index
        (by simpa using h_unit_J.map (Spec.preimage (t ≫ M.hom)).hom) t hq,
      class_laws := hClass, relative_dim := hSmooth,
      eq_of_level_coords_eq := fun {B} t t' h_base h_coord ↦ by
        have h_base' : t ≫ M.hom = t' ≫ M.hom := by
          let J₀ := carayolBaseDualQuot 𝒪 d P_pel.α Q b (r ^ 2 * N₀)
          let R₀ := carayolGoodLocRing D d S_bad r (Nat.card J₀) hw
          have _ : IsLocalization (carayolGoodSubmonoid D d S_bad r (Nat.card J₀)) R₀ :=
            Localization.subalgebra.isLocalization_subalgebra _ _ (carayolGoodSubmonoid_le_nzd hw)
          have h_pre : CommRingCat.ofHom (algebraMap (𝓞 (cmCompositum F d)) R₀) ≫ Spec.preimage (t ≫ M.hom) =
              CommRingCat.ofHom (algebraMap (𝓞 (cmCompositum F d)) R₀) ≫ Spec.preimage (t' ≫ M.hom) := by
            apply Spec.map_injective; simpa [Scheme.Spec_map, Category.assoc] using h_base
          have h_hom : Spec.preimage (t ≫ M.hom) = Spec.preimage (t' ≫ M.hom) := CommRingCat.hom_ext <|
            IsLocalization.ringHom_ext (carayolGoodSubmonoid D d S_bad r (Nat.card J₀))
              (congrArg CommRingCat.Hom.hom h_pre)
          simpa using congrArg Spec.map h_hom
        have hpi : (New.LineBundle.pi P).pull t = (New.LineBundle.pi P).pull t' := by
          simpa [← hN_pull, New.LineBundle.pull_pi] using
            congrArg New.LineBundle.pi (funext h_coord)
        exact hP_emb.ext hpi h_base' }
  let FC := mkCarayolFlatClosureDatum M (carayolSimilAdelic D d × UpperHalfPlane) η hη_sep A hSmooth
  exact ⟨{
    P_pel := P_pel, N₀ := N₀, r := r, i_cut := i_cut,
    hN₀_pos := hN₀_pos, hr3 := hr3, hr_odd := hr_odd, hQr := hQ_r, hQJ := hQ_J, hw := hw,
    FC := FC, hκ := rfl, hfinJ := hfinJ, hfinI := hfinI, Lg := Lg, hModI := hMod,
    X := X, hX_tot := rfl, P_lb := P,
    hP_emb := fun ftI ↦ isProjEmbedding_pi_change_fintype P _ ftI hP_emb,
    ι := ι, hι_fin := hfin_ι, j := j, e := ε, B_f := B_f, Fcm := Fcm,
    hact := hact, hodd := hodd, eT := eT, θ₀ := θ₀, pt := pt, compat := hcompat,
    h_over := fun n ↦ by
      dsimp only [FC, mkCarayolFlatClosureDatum]; rw [hη_over n]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hemb)),
    h_dense := hη_dense, h_spec_uhp := hη_spec, hB := hB_f, hFcm := hFcm,
    he_ker := hε_ker, he_fib := fun n ↦ he_fib n,
    he_smul := fun n c u ↦ he_smul c n u, he_quat := fun n q u ↦ hquat_act q n u,
    hΛ := hΛ, hθ₀ := hθ₀,
    he_coords := fun n u ↦ by
      dsimp only [X]; convert he_coords n u using 1; exact (congrFun (congrFun hfc_eq n) u).symm,
    hcoords := fun n a ↦ by
      dsimp only [FC, mkCarayolFlatClosureDatum]
      convert hcoords n a using 1
      · rfl
      · exact (congrFun (congrFun hlc_eq n) a).symm,
    hσ := hσ,
    h_hol_raw := fun g z₀ ↦ ⟨by simpa only [FC, mkCarayolFlatClosureDatum] using (hhol g z₀).1, by
      obtain ⟨c, hc₁, hc₂⟩ := (hhol g z₀).2
      exact ⟨c, hc₁, fun u₀ t ↦ (hc₂ u₀ t).congr (Filter.Eventually.of_forall fun p ↦ by
        dsimp only; split_ifs; { rw [hfib]; rfl }; rfl)⟩⟩,
    hP_unit := hP_unit }⟩

end Lib.HilbertGalois.Carayol
