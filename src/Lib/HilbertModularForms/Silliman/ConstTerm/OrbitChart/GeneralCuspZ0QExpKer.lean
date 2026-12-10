module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspZ0QExpKerAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspZ0QExpKerBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspZ0QExpMaps
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.HaveI

/-!
# Kernel & Injectivity Equivalence for `z0PiTens` and `z0PhiTens` (`GeneralCuspZ0QExpKer`)

Proves `ker_z0PiTens_iff`: `z0PhiTens stp u = 0 ↔ z0PiTens stp u = 0` for all `u`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section Z0QExpKer

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Exact kernel equivalence: `z0PhiTens stp u = 0 ↔ z0PiTens stp u = 0`. -/
lemma ker_z0PiTens_iff {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} {ch : GeneralCuspLiftChoice U 𝔫 q}
    (stp : Z0QExpSetup U 𝔫 q ch)
    (u : let M := U.G; let c₀ := ch.c₀; let c_q := ch.c_q
      letI := openAlgebraO (orbitBaseClosure M 𝔫 c₀).scheme.hom stp.V₁
      letI := openAlgebraO (M.C0_aug c_q).scheme.hom stp.V₂
      Γ(orbitBaseScheme M 𝔫 c₀, stp.V₁) ⊗[M.OGlob] Γ((M.C0_aug c_q).scheme.left, stp.V₂)) :
    let M := U.G; let c₀ := ch.c₀; let c_q := ch.c_q
    letI := openAlgebraO (orbitBaseClosure M 𝔫 c₀).scheme.hom stp.V₁
    letI := openAlgebraO (M.C0_aug c_q).scheme.hom stp.V₂
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) M.OGlob) := isDomain_formalQSeries
    z0PhiTens stp u = 0 ↔ z0PiTens stp u = 0 := by
  let M := U.G; let c₀ := ch.c₀; let c_q := ch.c_q; let g_q := ch.g_q
  let _ := openAlgebraO (orbitBaseClosure M 𝔫 c₀).scheme.hom stp.V₁
  let _ := openAlgebraO (M.C0_aug c_q).scheme.hom stp.V₂
  have : IsDomain M.OGlob := M.isDomain_OGlob
  have : NeZero ch.cp_q.D := ⟨ch.cp_q.hD_pos.ne'⟩
  have : IsDomain (FormalQSeries F ch.cp_q.M_big (CyclotomicField ch.cp_q.D ℚ)) := isDomain_formalQSeries
  have : IsDomain (FormalQSeries F (z0AmbLat ch) M.OGlob) := isDomain_formalQSeries
  have : IsDomain (FormalQSeries F (z0AmbLat ch) (CyclotomicField ch.cp_q.D ℚ)) := isDomain_formalQSeries
  let ιC := oGlobToBigCyc M 𝔫 ch.cp_q.D ch.cp_q.hD_div
  have hιC_inj : Function.Injective ιC := oGlobToBigCyc_inj M 𝔫 ch.cp_q.D ch.cp_q.hD_div
  let mapOC := mapFracFormalQSeriesRing (z0AmbLat ch) hιC_inj
  have hM₁ : (ch.cp_q.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ z0AmbLat ch := left_le_fracIdealSup _ _
  have hM₂ : (rmAugQLattice (P.t c_q) (M.he c_q) odd_one (M.hr c_q) : FractionalIdeal (𝓞 F)⁰ F) ≤
      z0AmbLat ch := right_le_fracIdealSup _ _
  obtain ⟨N_r, D_r, hDr0, _, _, hqr, fNr, fDr, hfNr_c, hfDr_c, hev_r⟩ := ch.td_q.qd.hqExp_eval_W stp.r_K1
  have hof_r_ne : ofSection stp.r_K1 (.of ℂ)
      ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g_q • stp.τ_wit)).left ≠ 0 :=
    (mem_basicOpen_iff_ofSection_ne ch.td_q.qd.ch.hW_K1_aff stp.r_K1 _
      (fun _ h ↦ stp.hW_K1'_le_W (stp.hτ_wit_K1 h))).mp (stp.hτ_wit_K1 trivial)
  have hfNr_wit : fNr stp.τ_wit ≠ 0 := by
    have ⟨hDr_wit, hN_wit⟩ := hev_r stp.τ_wit (fun _ h ↦ stp.hW_K1'_le_W (stp.hτ_wit_K1 h))
    rw [hN_wit]; exact mul_ne_zero hDr_wit hof_r_ne
  have hNr0 : N_r ≠ 0 := fun h0 ↦ hfNr_wit (by
    have hts := (hfNr_c stp.τ_wit).2; rw [h0, map_zero] at hts
    have hfun : (fun ν : PosSupport ch.cp_q.M_big ↦ (0 : FormalQSeries F ch.cp_q.M_big ℂ).coeff ν *
        eF ν.1 stp.τ_wit) = 0 := funext fun _ ↦ zero_mul _
    exact hts.unique (by rw [hfun]; exact hasSum_zero))
  have hfNr_nhd : ∀ᶠ z in 𝓝 (fun w ↦ (stp.τ_wit w : ℂ)),
      fNr (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≠ 0 := by
    have hcont : ContinuousAt (fun z : InfinitePlace F → ℂ ↦ fNr (fun w ↦ UpperHalfPlane.ofComplex (z w)))
        (fun w ↦ (stp.τ_wit w : ℂ)) :=
      (differentiableOn_of_isConvergentQSeries hfNr_c _ fun w ↦ (stp.τ_wit w).im_pos).continuousWithinAt.continuousAt
        (isOpen_halfSpaceSet.mem_nhds fun w ↦ (stp.τ_wit w).im_pos)
    refine hcont.eventually_ne ?_
    rwa [show (fun w ↦ UpperHalfPlane.ofComplex (stp.τ_wit w : ℂ)) = stp.τ_wit from
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (stp.τ_wit w).im_pos]
  obtain ⟨l, rfl⟩ := exists_list_tmul u
  choose k_of n_of halg hev_k1 using fun i : Fin l.length ↦ k1_clear_denom stp l[i].1
  choose N_a D_a hDa0 _ _ hqa fNa fDa hfNa_c hfDa_c hev_a using
    fun i : Fin l.length ↦ ch.td_q.qd.hqExp_eval_W (n_of i)
  choose N_b D_b hDb0 hbmul fNb fDb hfNb_c hfDb_c hev_b using
    fun i : Fin l.length ↦ rmAugNullChart_convergent_eval M c_q stp.ζ_T stp.hζ_T
      (((M.C0_aug c_q).scheme.left.presheaf.map (homOfLE stp.hV₂_eq.ge).op).hom l[i].2)
  have hD1_ne (i : Fin l.length) :
      formalQSeriesOfLe hM₁ (CyclotomicField ch.cp_q.D ℚ) (N_r ^ k_of i * D_a i) ≠ 0 :=
    (map_ne_zero_iff _ (formalQSeriesOfLe_inj hM₁ _)).mpr (mul_ne_zero (pow_ne_zero _ hNr0) (hDa0 i))
  have hD2_ne (i : Fin l.length) :
      formalQSeriesOfLe hM₂ (CyclotomicField ch.cp_q.D ℚ) (TateCuspData.mapFormalQSeries ιC (D_b i)) ≠ 0 :=
    (map_ne_zero_iff _ (formalQSeriesOfLe_inj hM₂ _)).mpr fun h0 ↦ hDb0 i (FormalQSeries.ext (funext fun ν ↦ by
      have hc := congrArg (fun f : FormalQSeries _ _ (CyclotomicField ch.cp_q.D ℚ) ↦ f.coeff ν) h0
      change ιC ((D_b i).coeff ν) = 0 at hc
      exact hιC_inj (hc.trans (map_zero ιC).symm)))
  have hterm (i : Fin l.length) : mapOC (z0PhiTens stp (l[i].1 ⊗ₜ[M.OGlob] l[i].2)) =
      mapOC (z0Phi₁ stp l[i].1) * mapOC (z0Phi₂ stp l[i].2) := by
    change mapOC (Algebra.TensorProduct.lift (z0Phi₁ stp) (z0Phi₂ stp) (fun _ _ ↦ Commute.all _ _)
        (l[i].1 ⊗ₜ[M.OGlob] l[i].2)) = _
    rw [Algebra.TensorProduct.lift_tmul, map_mul]
  have hmul_alg : mapOC (z0PhiTens stp (l.map fun p ↦ p.1 ⊗ₜ[M.OGlob] p.2).sum) *
      algebraMap _ _ (z0QDen hM₁ hM₂ ιC k_of N_r D_a D_b) =
      algebraMap _ _ (z0PSum hM₁ hM₂ ιC k_of N_r D_r N_a D_a N_b D_b) := by
    rw [list_map_sum_eq_fin_sum, map_sum, map_sum]
    simp only [hterm]
    exact map_sum_mul_prod_clear (algebraMap _ _) _ _ _ _ _ _
      (fun i ↦ (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hD1_ne i))
      (fun i ↦ (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hD2_ne i))
      (fun i ↦ z0Phi1_eq_div stp l[i].1 hM₁ (halg i) hNr0 hDr0 (hDa0 i) hqr (hqa i))
      (fun i ↦ z0Phi2_eq_div stp hM₂ l[i].2 (hD2_ne i) (hbmul i))
  have hev_b' : ∀ (i : Fin l.length) (τ : HilbertHalfSpace F),
      LandsIn ((U.G.C0_aug ch.c_q).point τ).left ((rmAugC0Bundle (U.G.C0_aug ch.c_q)).opens (Sum.inl 0)) →
      fDb i τ ≠ 0 ∧ fNb i τ = fDb i τ * ofSection
        (((U.G.C0_aug ch.c_q).scheme.left.presheaf.map (homOfLE stp.hV₂_eq.ge).op).hom l[i].2) (.of ℂ)
        ((U.G.C0_aug ch.c_q).point τ).left := hev_b
  have hev_k1' : ∀ (i : Fin l.length) (τ : HilbertHalfSpace F),
      LandsIn ((orbitK1Closure U.G 𝔫 ch.c₀ (muLine P 𝔫)).point (ch.g_q • τ)).left ((orbitK1Scheme U.G 𝔫 ch.c₀ (muLine P 𝔫)).basicOpen stp.r_K1) →
      ofSection l[i].1 (.of ℂ) ((orbitBaseClosure U.G 𝔫 ch.c₀).point (ch.g_q • τ)).left *
        (ofSection stp.r_K1 (.of ℂ) ((orbitK1Closure U.G 𝔫 ch.c₀ (muLine P 𝔫)).point (ch.g_q • τ)).left) ^ k_of i = ofSection (n_of i) (.of ℂ) ((orbitK1Closure U.G 𝔫 ch.c₀ (muLine P 𝔫)).point (ch.g_q • τ)).left := hev_k1
  have hev_r' : ∀ τ : HilbertHalfSpace F, LandsIn ((orbitK1Closure U.G 𝔫 ch.c₀ (muLine P 𝔫)).point (ch.g_q • τ)).left ch.td_q.qd.ch.W_K1 →
      fDr τ ≠ 0 ∧ fNr τ = fDr τ * ofSection stp.r_K1 (.of ℂ) ((orbitK1Closure U.G 𝔫 ch.c₀ (muLine P 𝔫)).point (ch.g_q • τ)).left := hev_r
  have hev_a' : ∀ (i : Fin l.length) (τ : HilbertHalfSpace F), LandsIn ((orbitK1Closure U.G 𝔫 ch.c₀ (muLine P 𝔫)).point (ch.g_q • τ)).left ch.td_q.qd.ch.W_K1 →
      fDa i τ ≠ 0 ∧ fNa i τ = fDa i τ * ofSection (n_of i) (.of ℂ) ((orbitK1Closure U.G 𝔫 ch.c₀ (muLine P 𝔫)).point (ch.g_q • τ)).left := hev_a
  have hpt_eval : ∀ᶠ z in 𝓝 (fun w ↦ (stp.τ_wit w : ℂ)),
      ∃ _hW : LandsIn ((Z0JoinGlob M 𝔫 c₀ c_q g_q).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left
          stp.W₀,
        ∃ c_nz : ℂ, c_nz ≠ 0 ∧
          z0FP_sum k_of fNr fDr fNa fDa fNb fDb (fun w ↦ UpperHalfPlane.ofComplex (z w)) =
            c_nz * ofSection (z0PiTens stp (l.map fun p ↦ p.1 ⊗ₜ[M.OGlob] p.2).sum) (.of ℂ)
              ((Z0JoinGlob M 𝔫 c₀ c_q g_q).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left := by
    filter_upwards [stp.hτ_wit_Z0, hW_K1_nhd_wit stp, hfNr_nhd] with z hz_W0 hz_WK1 hz_Nr
    exact ⟨hz_W0, z0_pt_eval stp l k_of n_of hev_k1' hev_r' hev_a' hev_b' _ hz_W0 hz_WK1 hz_Nr⟩
  have : AlgebraicGeometry.IsIntegral (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.left :=
    isIntegral_Z0JoinGlob M 𝔫 c₀ c_q ch.hg_q_gl2
  have hiff := z0Ker_abstract (Z0 := (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.left)
    (pt_Z0 := fun τ ↦ ((Z0JoinGlob M 𝔫 c₀ c_q g_q).point τ).left)
    (N_r := N_r) (D_r := D_r) (N_a := N_a) (D_a := D_a) (N_b := N_b) (D_b := D_b)
    (fNr := fNr) (fDr := fDr) (fNa := fNa) (fDa := fDa) (fNb := fNb) (fDb := fDb)
    hM₁ hM₂ ιC hιC_inj (bigCycToComplex M 𝔫 ch.cp_q.D ch.cp_q.hD_div)
    (RingHom.injective _) M.ιO (bigCycToComplex_comp_oGlobToBigCyc M 𝔫 ch.cp_q.D ch.cp_q.hD_div)
    k_of hNr0 hDa0 hDb0 hfNr_c hfDr_c hfNa_c hfDa_c hfNb_c hfDb_c
    (fun _ hz₀ ↦ holomorphicAt_Z0JoinGlob_left M 𝔫 c₀ c_q ch.hg_q_gl2 hz₀)
    (Z0JoinGlob M 𝔫 c₀ c_q g_q).isSeparatingFamily stp.hW₀_aff
    (z0PiTens stp (l.map fun p ↦ p.1 ⊗ₜ[M.OGlob] p.2).sum) stp.τ_wit
    (mapOC (z0PhiTens stp (l.map fun p ↦ p.1 ⊗ₜ[M.OGlob] p.2).sum)) (by convert hmul_alg using 2) hpt_eval
  exact ⟨fun h0 ↦ hiff.mp (by rw [h0, map_zero]), fun h0 ↦ (RingHom.injective mapOC) (by
    rw [hiff.mpr h0, map_zero])⟩

end Z0QExpKer

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
