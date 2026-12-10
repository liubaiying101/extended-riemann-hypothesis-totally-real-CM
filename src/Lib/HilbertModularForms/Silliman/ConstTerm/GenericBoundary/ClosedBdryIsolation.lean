module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.HFracTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueCuspCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.GenericPointData
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.EvalKerMap
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.PuncturedCompat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Over

/-!
# Generic Closed-Point Boundary Isolation

Proves `S7OptionCBridgeData.hbdry_c` generically from an orbit-level `haug_prime` hypothesis:
1. `chartPrimePoint D Q`: the point of `Y` induced by a prime `Q : PrimeSpectrum D.T` via
   `D.φ : Γ(Y, D.W) →+* D.T` (equivalently via `D.ψ : 𝒪_{Y, D.c} →+* D.T`).
2. `exists_chartPrimePoint_of_specializes`: for any locally Noetherian `Y`, every `y ⤳ D.c` lifts
   to some `Q : PrimeSpectrum D.T` with `chartPrimePoint D Q = y`, via faithful flatness of the
   Noetherian local completion `𝒪_{Y, D.c} →+* Ô_{Y, D.c}` together with `D.hint` and `D.hinj`
   (without needing `CompletedStalkHFracBundle`).
3. `prime_eq_augIdeal_or_maximalIdeal_of_augIdeal_le`: over a DVR `O'`, the only primes of
   `D.T` containing `augIdeal O'` are `augIdeal O'` and `maximalIdeal D.T`.
4. `hbdry_c_of_chart_augPrime`, `hbdry_c_of_orbit_augPrime`, and `hbdry_c_of_orbit_augPrime'`:
   proves `hbdry_c` for `OC.chart c` on `levelCoverTrue U 𝔫` from the orbit-level `haug_prime`
   hypothesis on `OC.chartOrb q`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary

section GenericChartIsolation

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
  [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}

/-- Image in `Y` of a prime ideal `Q : PrimeSpectrum D.T` along `D.φ : Γ(Y, D.W) →+* D.T`. -/
def chartPrimePoint (D : FormalCuspChartData (F := F) O' toBase) (Q : PrimeSpectrum D.T) : Y :=
  D.hW.fromSpec (Spec.map (CommRingCat.ofHom D.φ) Q)

theorem chartPrimePoint_eq_fromSpecStalk (D : FormalCuspChartData (F := F) O' toBase)
    (Q : PrimeSpectrum D.T) :
    chartPrimePoint D Q = Y.fromSpecStalk D.c (Spec.map (CommRingCat.ofHom D.ψ) Q) := by
  have hmap : Spec.map (CommRingCat.ofHom D.φ) =
      Spec.map (CommRingCat.ofHom D.ψ) ≫ Spec.map (Y.presheaf.germ D.W D.c D.hc_mem) := by
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun a ↦ (D.hψ_germ a).symm
  unfold chartPrimePoint
  rw [← D.hW.fromSpecStalk_eq_fromSpecStalk D.hc_mem, IsAffineOpen.fromSpecStalk, hmap]
  rfl

private lemma specializes_of_openImmersion {X Z : Scheme.{0}} (ι : X ⟶ Z) [IsOpenImmersion ι]
    {x₁ x₂ : X} (h : ι x₁ ⤳ ι x₂) : x₁ ⤳ x₂ := by
  rw [specializes_iff_forall_open]
  intro U hU hx₂
  obtain ⟨x, hxU, hxeq⟩ :=
    h.mem_open (ι.isOpenEmbedding.isOpen_iff_image_isOpen.mp hU) ⟨x₂, hx₂, rfl⟩
  exact ι.isOpenEmbedding.injective hxeq ▸ hxU

private lemma exists_prime_comap_eq_of_faithfullyFlat {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] (p : Ideal R) [p.IsPrime] :
    ∃ q : Ideal S, q.IsPrime ∧ q.comap (algebraMap R S) = p := by
  let M : Submonoid S := p.primeCompl.map (algebraMap R S).toMonoidHom
  have hdisj : Disjoint (M : Set S) (p.map (algebraMap R S) : Set S) := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ hmem
    have hcomap : r ∈ (p.map (algebraMap R S)).comap (algebraMap R S) := hmem
    rw [Ideal.comap_map_eq_self_of_faithfullyFlat (A := R) (B := S) p] at hcomap
    exact hr hcomap
  obtain ⟨q, hq_prime, hq_le, hq_disj⟩ :=
    Ideal.exists_le_prime_disjoint (p.map (algebraMap R S)) M hdisj.symm
  refine ⟨q, hq_prime, le_antisymm ?_ (Ideal.map_le_iff_le_comap.mp hq_le)⟩
  intro r hr
  by_contra hnr
  exact Set.disjoint_left.mp hq_disj hr ⟨r, hnr, rfl⟩

/-- Every generalization `y ⤳ D.c` on a locally Noetherian scheme `Y` is the image under
`chartPrimePoint D` of some prime `Q : PrimeSpectrum D.T`. -/
theorem exists_chartPrimePoint_of_specializes [IsLocallyNoetherian Y]
    (D : FormalCuspChartData (F := F) O' toBase) {y : Y} (hsp : y ⤳ D.c) :
    ∃ Q : PrimeSpectrum D.T, chartPrimePoint D Q = y := by
  have hyW : y ∈ D.W := hsp.mem_open D.W.isOpen D.hc_mem
  let py : PrimeSpectrum Γ(Y, D.W) := D.hW.primeIdealOf ⟨y, hyW⟩
  let pc : PrimeSpectrum Γ(Y, D.W) := D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩
  have hpy_sp : py ⤳ pc := by
    refine specializes_of_openImmersion D.hW.fromSpec ?_
    rw [D.hW.fromSpec_primeIdealOf ⟨y, hyW⟩, D.hW.fromSpec_primeIdealOf ⟨D.c, D.hc_mem⟩]
    exact hsp
  have hpy_le : py.asIdeal ≤ pc.asIdeal := (PrimeSpectrum.le_iff_specializes py pc).mpr hpy_sp
  let R_c := Y.presheaf.stalk D.c
  let g_c : Γ(Y, D.W) →+* R_c := (Y.presheaf.germ D.W D.c D.hc_mem).hom
  let _ : Algebra Γ(Y, D.W) R_c := g_c.toAlgebra
  have _ : IsLocalization pc.asIdeal.primeCompl R_c := D.hW.isLocalization_stalk ⟨D.c, D.hc_mem⟩
  have hdisj : Disjoint (pc.asIdeal.primeCompl : Set Γ(Y, D.W)) (py.asIdeal : Set Γ(Y, D.W)) :=
    Set.disjoint_left.mpr fun a ha hmem ↦ ha (hpy_le hmem)
  let pR : Ideal R_c := py.asIdeal.map g_c
  have hpR : pR.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint pc.asIdeal.primeCompl R_c py.asIdeal py.isPrime hdisj
  have hpR_comap : pR.comap g_c = py.asIdeal := by
    refine le_antisymm (fun a ha ↦ ?_) Ideal.le_comap_map
    obtain ⟨⟨b, s⟩, hs⟩ :=
      (IsLocalization.mem_map_algebraMap_iff pc.asIdeal.primeCompl R_c).mp ha
    have hmul : g_c (s.1 * a) = g_c b.1 := by
      rw [map_mul, mul_comm]
      exact hs
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists pc.asIdeal.primeCompl R_c).mp hmul
    have hmem : t.1 * (s.1 * a) ∈ py.asIdeal := by
      rw [ht]
      exact py.asIdeal.mul_mem_left t.1 b.2
    have hsa : s.1 * a ∈ py.asIdeal :=
      (py.isPrime.mem_or_mem hmem).resolve_left fun h ↦ t.2 (hpy_le h)
    exact (py.isPrime.mem_or_mem hsa).resolve_left fun h ↦ s.2 (hpy_le h)
  let R_hat := AdicCompletion (maximalIdeal R_c) R_c
  let _ : IsLocalRing R_hat :=
    TauCeti.AdicCompletion.isLocalRing_of_le le_rfl (IsNoetherian.noetherian _)
  have hmax_hat : maximalIdeal R_hat = (maximalIdeal R_c).map (algebraMap R_c R_hat) :=
    TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le le_rfl (IsNoetherian.noetherian _)
  have _ : IsLocalHom (algebraMap R_c R_hat) := isLocalHom_of_map_le _ hmax_hat.ge
  have _ : Module.FaithfullyFlat R_c R_hat := Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨q_hat, hq_prime, hq_comap⟩ :=
    exists_prime_comap_eq_of_faithfullyFlat (R := R_c) (S := R_hat) pR
  let f_hat : R_hat →+* D.T := formalRingQ0LatAdicLiftHom D.ψ
  let _ : Algebra R_hat D.T := f_hat.toAlgebra
  have _ : Algebra.IsIntegral R_hat D.T := ⟨D.hint⟩
  have hker_bot : (⊥ : Ideal D.T).under R_hat = ⊥ := by
    rw [Ideal.under_def, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot f_hat).mp D.hinj
  obtain ⟨Q_id, -, hQ_prime, hQ_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := R_hat) (S := D.T) q_hat ⊥ (hker_bot ▸ bot_le)
  have hf_comp : f_hat.comp (algebraMap R_c R_hat) = D.ψ :=
    RingHom.ext fun r ↦ formalRingQ0LatAdicLiftHom_of D.ψ r
  have hQ_comap_φ : Q_id.comap D.φ = py.asIdeal := by
    have hψ_comp : D.ψ.comp g_c = D.φ := RingHom.ext D.hψ_germ
    rw [← hψ_comp, ← Ideal.comap_comap, ← hf_comp, ← Ideal.comap_comap]
    change ((Q_id.under R_hat).comap (algebraMap R_c R_hat)).comap g_c = py.asIdeal
    rw [hQ_under, hq_comap, hpR_comap]
  refine ⟨⟨Q_id, hQ_prime⟩, ?_⟩
  unfold chartPrimePoint
  have hspec : Spec.map (CommRingCat.ofHom D.φ) (⟨Q_id, hQ_prime⟩ : PrimeSpectrum D.T) = py :=
    PrimeSpectrum.ext hQ_comap_φ
  rw [hspec]
  exact D.hW.fromSpec_primeIdealOf ⟨y, hyW⟩

private lemma constCoeffHom_constHom_eq (D : FormalCuspChartData (F := F) O' toBase) (o : O') :
    FormalRingQ0Lat.constCoeffHom (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
      (U := D.U) (hU := D.hU) (hUL := D.hUL) O' (FormalRingQ0Lat.constHom O' o) = o := by
  classical
  change (if PosSupport.zero D.M_hi = PosSupport.zero D.M_hi then o else 0) = o
  exact ite_eq_left rfl

/-- Over a DVR `O'`, every prime ideal of `D.T` containing `augIdeal O'` is either
`augIdeal O'` or `maximalIdeal D.T`. -/
theorem prime_eq_augIdeal_or_maximalIdeal_of_augIdeal_le
    (D : FormalCuspChartData (F := F) O' toBase)
    (Q : Ideal D.T) [hQ : Q.IsPrime]
    (hle : FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
      (U := D.U) (hU := D.hU) (hUL := D.hUL) O' ≤ Q) :
    letI : IsLocalRing D.T := isLocalRing_formalRingQ0Lat
    Q = FormalRingQ0Lat.augIdeal O' ∨ Q = maximalIdeal D.T := by
  let _ : IsLocalRing D.T := isLocalRing_formalRingQ0Lat
  let P : Ideal O' := Q.comap (FormalRingQ0Lat.constHom O')
  have hP : P.IsPrime := hQ.comap _
  have hmem_iff (t : D.T) : t ∈ Q ↔ FormalRingQ0Lat.constCoeffHom O' t ∈ P := by
    have hdiff : t - FormalRingQ0Lat.constHom O' (FormalRingQ0Lat.constCoeffHom O' t) ∈ Q := by
      apply hle
      change FormalRingQ0Lat.constCoeffHom O'
        (t - FormalRingQ0Lat.constHom O' (FormalRingQ0Lat.constCoeffHom O' t)) = 0
      rw [map_sub, constCoeffHom_constHom_eq D, sub_self]
    exact ⟨fun ht ↦ by
        have h := Q.sub_mem ht hdiff
        rwa [sub_sub_cancel] at h,
      fun hp ↦ by
        have h := Q.add_mem hdiff hp
        rwa [sub_add_cancel] at h⟩
  by_cases hbot : P = ⊥
  · left
    ext t
    rw [hmem_iff t, hbot, Ideal.mem_bot]
    exact Iff.rfl
  · right
    have hP_max : P = maximalIdeal O' :=
      IsLocalRing.eq_maximalIdeal (hP.isMaximal hbot)
    ext t
    rw [hmem_iff t, hP_max, mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
      isUnit_iff_constCoeff_formalRingQ0Lat]
    exact Iff.rfl

/-- Generic closed-point boundary isolation for a single `FormalCuspChartData`: if every prime
`Q : PrimeSpectrum D.T` landing outside `U_open` contains `augIdeal O'`, then the only
generalizations of `D.c` outside `U_open` are `D.c` and `D.genericPoint`. -/
theorem hbdry_c_of_chart_augPrime [IsLocallyNoetherian Y]
    (D : FormalCuspChartData (F := F) O' toBase) (U_open : Y.Opens)
    (haug_prime : ∀ Q : PrimeSpectrum D.T,
      chartPrimePoint D Q ∉ U_open →
      FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) O' ≤ Q.asIdeal)
    (y : Y) (hy : y ∉ U_open) (hsp : y ⤳ D.c) :
    y = D.c ∨ y = D.genericPoint := by
  let _ : IsLocalRing D.T := isLocalRing_formalRingQ0Lat
  obtain ⟨Q, rfl⟩ := exists_chartPrimePoint_of_specializes D hsp
  have hle := haug_prime Q hy
  rw [chartPrimePoint_eq_fromSpecStalk D Q]
  rcases prime_eq_augIdeal_or_maximalIdeal_of_augIdeal_le D Q.asIdeal hle with haug | hmax
  · right
    have _ : (RingHom.ker D.evalStalkHom).IsPrime := by
      change ((⊥ : Ideal O').comap D.evalStalkHom).IsPrime
      infer_instance
    have hcomap : Spec.map (CommRingCat.ofHom D.ψ) Q =
        (⟨RingHom.ker D.evalStalkHom, inferInstance⟩ : PrimeSpectrum (Y.presheaf.stalk D.c)) := by
      apply PrimeSpectrum.ext
      change Q.asIdeal.comap D.ψ = RingHom.ker D.evalStalkHom
      rw [haug]
      rfl
    rw [hcomap]
    exact fromSpecStalk_evalKer_eq D
  · left
    have hQ_cp : Q = closedPoint D.T := PrimeSpectrum.ext hmax
    rw [hQ_cp]
    change Y.fromSpecStalk D.c (PrimeSpectrum.comap D.ψ (closedPoint D.T)) = D.c
    rw [IsLocalRing.comap_closedPoint D.ψ]
    exact fromSpecStalk_closedPoint_eq_of_mem_affine D.hW D.hc_mem

end GenericChartIsolation

section TrueCoverClosedBdry

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Closed-point boundary isolation `S7OptionCBridgeData.hbdry_c` on `levelCoverTrue U 𝔫`,
deduced generically from an orbit-level `haug_prime` hypothesis on `OC.chartOrb`. -/
theorem hbdry_c_of_orbit_augPrime {U : S7CommonUnramifiedSetup P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
    {Q_mod : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q_mod)
    (haug_prime : ∀ (q : Quotient (cuspDiaSetoid p 𝔫)) (Q : PrimeSpectrum (OC.chartOrb q).T),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      yOrbUnrToGlobal U 𝔫 (OC.orbIdx q) (chartPrimePoint (OC.chartOrb q) Q) ∉
        yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx q)) →
      FormalRingQ0Lat.augIdeal U.S.OUnr ≤ Q.asIdeal)
    (c : CuspPUnramFin p 𝔫)
    (y : (levelCoverTrue U 𝔫).Y') (hy_nU : y ∉ levelCoverTrueAbelianOpen U 𝔫)
    (hsp : y ⤳ (OC.chart c).c) :
    y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let o := OC.orbIdx ⟦c⟧
  let q₀ := OC.compQ ⟦c⟧
  let g := OC.cuspStepG c
  have _ : IsLocallyNoetherian (yOrbUnr U 𝔫 o) := isLocallyNoetherian_yOrbUnr U 𝔫 o
  let _ : IsOpenImmersion (yTrueUnrι U 𝔫 o q₀) := isOpenImmersion_yTrueUnrι U 𝔫 o q₀
  let ι_c : yOrbUnr U 𝔫 o ⟶ (levelCoverTrue U 𝔫).Y' :=
    yTrueUnrι U 𝔫 o q₀ ≫ ((levelCoverTrue U 𝔫).σY' g).asIso.hom
  have hsec_eq : (OC.chart c).section_ = (OC.chartOrb ⟦c⟧).section_ ≫ ι_c := by
    change (OC.toS7OrbitCuspChartData.chart c).section_ = _
    rw [OC.toS7OrbitCuspChartData.chart_section c]
    change (chartOfYOrbUnr U 𝔫 o q₀ (OC.chartOrb ⟦c⟧)).section_ ≫ _ = _
    rw [chartOfYOrbUnr_section]
    rfl
  have hc_eq : (OC.chart c).c = ι_c (OC.chartOrb ⟦c⟧).c := by
    rw [← (OC.chart c).section_closedPoint, ← (OC.chartOrb ⟦c⟧).section_closedPoint]
    exact congrArg (fun f : Spec (.of U.S.OUnr) ⟶ (levelCoverTrue U 𝔫).Y' ↦
      f (closedPoint U.S.OUnr)) hsec_eq
  have hη_eq : (OC.chart c).genericPoint = ι_c (OC.chartOrb ⟦c⟧).genericPoint :=
    congrArg (fun f : Spec (.of U.S.OUnr) ⟶ (levelCoverTrue U 𝔫).Y' ↦
      f (genericPoint (Spec (.of U.S.OUnr)))) hsec_eq
  obtain ⟨y₀, hy₀_eq⟩ := hsp.mem_open ι_c.opensRange.isOpen ⟨(OC.chartOrb ⟦c⟧).c, hc_eq.symm⟩
  have hsp₀ : y₀ ⤳ (OC.chartOrb ⟦c⟧).c :=
    specializes_of_openImmersion ι_c (hy₀_eq.symm ▸ hc_eq ▸ hsp)
  let U_orb : (yOrbUnr U 𝔫 o).Opens :=
    yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)
  have hy₀_nU : y₀ ∉ U_orb := by
    intro hmem
    have h1 : yTrueUnrι U 𝔫 o q₀ y₀ ∈ levelCoverTrueAbelianOpen U 𝔫 := by
      change levelCoverTrueToGlobal U 𝔫 (yTrueUnrι U 𝔫 o q₀ y₀) ∈ yTrueAbelianOpenμ U.G 𝔫
      rw [← Scheme.Hom.comp_apply, yTrueUnrι_toGlobal, Scheme.Hom.comp_apply]
      exact (mem_yTrueAbelianOpenOfField_comp U.G 𝔫 (orbitFieldFamμ U.G 𝔫) o q₀ _).mpr hmem
    have h2 : ι_c y₀ ∈ levelCoverTrueAbelianOpen U 𝔫 :=
      ((isInvariant_levelCoverTrueAbelianOpen U 𝔫).apply_mem_iff g).mpr h1
    exact hy_nU (hy₀_eq ▸ h2)
  rcases hbdry_c_of_chart_augPrime (OC.chartOrb ⟦c⟧) U_orb
      (fun Q hQ ↦ haug_prime ⟦c⟧ Q hQ) y₀ hy₀_nU hsp₀ with rfl | rfl
  · exact Or.inl (hy₀_eq.symm.trans hc_eq.symm)
  · exact Or.inr (hy₀_eq.symm.trans hη_eq.symm)

/-- Convenience variant of `hbdry_c_of_orbit_augPrime` formulated with an explicit prime ideal
`(Q : Ideal (OC.chartOrb q).T) (hQ : Q.IsPrime)`. -/
theorem hbdry_c_of_orbit_augPrime' {U : S7CommonUnramifiedSetup P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
    {Q_mod : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q_mod)
    (haug_prime : ∀ (q : Quotient (cuspDiaSetoid p 𝔫)) (Q : Ideal (OC.chartOrb q).T)
      (hQ : Q.IsPrime),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      yOrbUnrToGlobal U 𝔫 (OC.orbIdx q) (chartPrimePoint (OC.chartOrb q) ⟨Q, hQ⟩) ∉
        yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 (OC.orbIdx q)) →
      FormalRingQ0Lat.augIdeal U.S.OUnr ≤ Q)
    (c : CuspPUnramFin p 𝔫)
    (y : (levelCoverTrue U 𝔫).Y') (hy_nU : y ∉ levelCoverTrueAbelianOpen U 𝔫)
    (hsp : y ⤳ (OC.chart c).c) :
    y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint :=
  hbdry_c_of_orbit_augPrime OC (fun q Q hQ ↦ haug_prime q Q.asIdeal Q.isPrime hQ) c y hy_nU hsp

end TrueCoverClosedBdry

end Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary
