module

public import Lib.HilbertModularForms.Geometry.Engine.GAGASheetBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitFormGrowth
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.RatPolyGrowth
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ModCharpoly
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitNoetherAlg
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitSegreRatioEval
import Lib.HilbertModularForms.Silliman.Rationality.RatioStabilizer
import Lib.HilbertModularForms.Silliman.Rationality.SheetedCoverConstruction
import Mathlib.Algebra.CharP.Pi
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraicity & Segre-Chart Integrality of `Gamma P 𝔫 c₀`-Forms (`OrbitFormAlgebraicity`)

Proves `gamma_form_div_segre_pow_mem_and_integral`: for `2 ≤ [F : ℚ]`, any `d > 0`, `D = d * I`,
any `φ ∈ ClassicalSubgroupForms (Gamma P 𝔫 c₀) (D * segreWeight)`, and any `s` with
`segreThetaForm s ≠ 0`, the meromorphic quotient `φ / (segreThetaForm s)^D` lies in
`ℂ(range (orbitK1ToFracℂ M 𝔫 c₀))` and is integral over `ℂ[segreThetaForm s' / segreThetaForm s]`.
-/

@[expose] public section

noncomputable section

open Complex Filter NumberField NumberField.InfinitePlace TauCeti TauCeti.GlobalNumberFields
  TauCeti.HilbertModular Topology UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma ratio_eq_of_gamma0_smul (hF : 2 ≤ Module.finrank ℚ F)
    {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F}
    [Fintype (OrbitBaseSegreCoord M 𝔫 c₀)]
    (pkg : OrbitSheetPackage M 𝔫 c₀) (d : ℕ)
    {φ : HilbertHalfSpace F → ℂ}
    (hφ : φ ∈ ClassicalSubgroupForms (Gamma P 𝔫 c₀)
      ((d * orbitIndexInOne M 𝔫 c₀ * segreWeight M 𝔫 c₀ : ℕ) : ℤ))
    {γ : GL (Fin 2) F} (hγ : γ ∈ pkg.Γ₀) (τ : HilbertHalfSpace F) :
    let D := d * orbitIndexInOne M 𝔫 c₀
    φ (γ • τ) / pkg.nn.f₀.1 (γ • τ) ^ D = φ τ / pkg.nn.f₀.1 τ ^ D := by
  intro D
  let wt : ℤ := ((D * segreWeight M 𝔫 c₀ : ℕ) : ℤ)
  have h1 : automorphyFactor wt γ τ * φ (γ • τ) = φ τ :=
    congrFun ((mem_classicalSubgroupForms_iff.mp hφ).1 γ (pkg.hΓ₀G hγ)) τ
  have h2 : automorphyFactor wt γ τ * pkg.nn.f₀.1 (γ • τ) ^ D = pkg.nn.f₀.1 τ ^ D := by
    have hs := congrFun (slash_f0_pow_of_mem_Γ₀ hF pkg d hγ) τ
    simpa only [slash, SubmonoidClass.coe_pow, Pi.pow_apply, wt, D] using hs
  rw [← h1, ← h2, mul_div_mul_left _ _ (automorphyFactor_ne_zero_of_gl wt γ τ)]

/-- **Algebraicity and Segre-chart integrality of `Gamma P 𝔫 c₀`-forms.** -/
theorem gamma_form_div_segre_pow_mem_and_integral (hF : 2 ≤ Module.finrank ℚ F)
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {d : ℕ} (hd : 0 < d) {φ : HolomorphicHalfSpaceRing F}
    (hφ : φ.1 ∈ ClassicalSubgroupForms (Gamma P 𝔫 c₀)
      ((d * orbitIndexInOne M 𝔫 c₀ * segreWeight M 𝔫 c₀ : ℕ) : ℤ))
    (s : OrbitBaseSegreCoord M 𝔫 c₀) (hs : segreThetaForm M 𝔫 c₀ s ≠ 0) :
    let D := d * orbitIndexInOne M 𝔫 c₀
    let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
    ιH φ / ιH (segreThetaForm M 𝔫 c₀ s ^ D) ∈
        IntermediateField.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀)) ∧
      IsIntegral (Algebra.adjoin ℂ (Set.range fun s' : OrbitBaseSegreCoord M 𝔫 c₀ ↦
        ιH (segreThetaForm M 𝔫 c₀ s') / ιH (segreThetaForm M 𝔫 c₀ s)))
        (ιH φ / ιH (segreThetaForm M 𝔫 c₀ s ^ D)) := by
  let : Fintype (OrbitBaseSegreCoord M 𝔫 c₀) := Fintype.ofFinite _
  let D := d * orbitIndexInOne M 𝔫 c₀
  let wS := segreWeight M 𝔫 c₀
  let g := Fintype.card (InfinitePlace F)
  let L := FractionRing (HolomorphicHalfSpaceRing F)
  let emb : HolomorphicHalfSpaceRing F →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ _ L
  have hD_pos : 0 < D := Nat.mul_pos hd (orbitIndexInOne_pos M 𝔫 c₀)
  obtain ⟨pkg⟩ := exists_orbitSheetPackage hF M 𝔫 c₀
  have hφ_Γ₁ : φ ∈ classicalSubgroupSubmodule (orbitΓ₁ M 𝔫 c₀) ((D * wS : ℕ) : ℤ) :=
    mem_classicalSubgroupSubmodule_iff.mpr (classicalSubgroupForms_anti (orbitΓ₁_le_gamma M 𝔫 c₀) _ hφ)
  obtain ⟨Q, hQ_ne, hQ_eval⟩ := exists_algDep_classicalSubgroup
    (hasSubpolyGrowth_orbitΓ₁ M 𝔫 c₀) (segreWeight_pos M 𝔫 c₀) hD_pos
    (pkg.nn.hf₀_mem hF) pkg.nn.hf₀_ne pkg.nn.fb (pkg.nn.hfb_mem hF) hφ_Γ₁
  have hQ_deg : 1 ≤ Q.natDegree :=
    one_le_natDegree_of_algDep_of_algIndep pkg.nn.hx_indep hQ_ne hQ_eval
  let Δ := monicDiscriminant pkg.R pkg.e
  obtain ⟨hΔB_ne, αSheet, τSheet, hsplit, hSheet_x, hSheet_local⟩ := pkg.hsheets
  let hSheet : (Fin g → ℂ) → Fin pkg.e → ℂ := fun x j ↦
    φ.1 (τSheet x j) / pkg.nn.f₀.1 (τSheet x j) ^ D
  let Dcov : SheetedCoverData g pkg.e :=
    sheetedCoverData_of_monic_separable pkg.he pkg.R pkg.hR_monic pkg.hR_deg
      pkg.hR_irred.separable (Δ * pkg.B) hΔB_ne αSheet hSheet hsplit Q hQ_deg
      (fun x hx j ↦ by
        have hBx : MvPolynomial.eval x (Δ * pkg.B) ≠ 0 :=
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (by simpa [map_mul] using hx)).1).2
        have hf0_ne := (hSheet_x x hBx j ⟨0, Fintype.card_pos⟩).1
        exact eval_algDep_at_halfSpace pkg.nn.hf₀_ne hQ_eval hf0_ne
          (fun k ↦ (hSheet_x x hBx j k).2.1))
      (fun x₀ hx₀ ↦ by
        have hBx₀ : MvPolynomial.eval x₀ (Δ * pkg.B) ≠ 0 :=
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (by simpa [map_mul] using hx₀)).1).2
        have hΔx₀ : MvPolynomial.eval x₀ Δ ≠ 0 := (mul_ne_zero_iff.mp (by simpa [map_mul] using hBx₀)).1
        have hinj₀ := injective_roots_of_eval_monicDiscriminant_ne_zero (hsplit x₀ hBx₀) hΔx₀
        obtain ⟨W₀, hW₀, α', τ', hdiff₀, hperm₀⟩ := hSheet_local x₀ hBx₀ fun i j hij ↦ hinj₀.ne hij
        let W := W₀ ∩ {x | MvPolynomial.eval x (Δ * pkg.B) ≠ 0}
        have hW : W ∈ 𝓝 x₀ := Filter.inter_mem hW₀
          ((continuous_mvPoly_eval (Δ * pkg.B)).continuousAt.eventually_ne hBx₀)
        let h' : (Fin g → ℂ) → Fin pkg.e → ℂ := fun x j ↦
          φ.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' x j w)) /
            pkg.nn.f₀.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' x j w)) ^ D
        refine ⟨W, hW, α', h', fun j ↦ ⟨(hdiff₀ j).1.mono Set.inter_subset_left, fun x hx ↦ ?_⟩,
          fun x hx ↦ ?_⟩
        · have hτ_mem := (hdiff₀ j).2.2 x hx.1
          have hτ_diff := ((hdiff₀ j).2.1.mono Set.inter_subset_left) x hx
          have hcomp (u : HolomorphicHalfSpaceRing F) :
              DifferentiableWithinAt ℂ (fun y ↦ u.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' y j w))) W x :=
            DifferentiableWithinAt.comp (g := fun z : InfinitePlace F → ℂ ↦ u.1 (fun w ↦ UpperHalfPlane.ofComplex (z w)))
              (f := fun y ↦ τ' y j) x
              ((u.2 (τ' x j) hτ_mem).differentiableAt (isOpen_halfSpaceSet.mem_nhds hτ_mem)).differentiableWithinAt
              hτ_diff (Set.mapsTo_univ _ _)
          have hf0_ne : pkg.nn.f₀.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' x j w)) ≠ 0 := by
            obtain ⟨σ, hσ⟩ := hperm₀ x hx.1
            obtain ⟨γ, hγ, hγ_eq⟩ := (hσ j).2
            have hne_s := (hSheet_x x hx.2 (σ j) ⟨0, Fintype.card_pos⟩).1
            have := (pkg.hinv γ⁻¹ (inv_mem hγ) _ hne_s).1
            rwa [← hγ_eq, inv_smul_smul] at this
          let f1 : (Fin g → ℂ) → ℂ := fun y ↦ φ.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' y j w))
          let f2 : (Fin g → ℂ) → ℂ := fun y ↦ pkg.nn.f₀.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' y j w)) ^ D
          have hf1 : DifferentiableWithinAt ℂ f1 W x := hcomp φ
          have hf2 : DifferentiableWithinAt ℂ f2 W x := (hcomp pkg.nn.f₀).pow D
          change DifferentiableWithinAt ℂ (fun y ↦ f1 y / f2 y) W x
          simp_rw [div_eq_mul_inv]
          exact hf1.mul (hf2.inv (show f2 x ≠ 0 from pow_ne_zero D hf0_ne))
        · obtain ⟨σ, hσ⟩ := hperm₀ x hx.1
          refine ⟨σ, fun j ↦ ⟨(hσ j).1, ?_⟩⟩
          obtain ⟨γ, hγ, hγ_eq⟩ := (hσ j).2
          dsimp only [h', hSheet]; rw [← hγ_eq]
          exact (ratio_eq_of_gamma0_smul hF pkg d hφ hγ _).symm)
  obtain ⟨Q₀, Ac, hQ₀_ne, hQ₀_eq⟩ := exists_rational_sheet_expr Dcov
  have hP_to_ΔB {x} (hx : MvPolynomial.eval x Dcov.P ≠ 0) :
      MvPolynomial.eval x (Δ * pkg.B) ≠ 0 := by
    change MvPolynomial.eval x (Δ * (Δ * pkg.B) * Q.leadingCoeff) ≠ 0 at hx
    simp only [map_mul, mul_ne_zero_iff] at hx ⊢; exact ⟨hx.1.2.1, hx.1.2.2⟩
  -- Lift rational sheet relation to `FractionRing (HolomorphicHalfSpaceRing F)`.
  let x_frac : Fin g → L := fun k ↦ emb (pkg.nn.fb k) / emb pkg.nn.f₀
  let φ_x : MvPolynomial (Fin g) ℂ →+* L := MvPolynomial.eval₂Hom (algebraMap ℂ L) x_frac
  let u : L := emb φ / emb (pkg.nn.f₀ ^ D)
  let α : L := emb pkg.A / emb (pkg.nn.f₀ ^ pkg.m)
  have hu_expr : φ_x Q₀ * u = ∑ r : Fin pkg.e, φ_x (Ac r) * α ^ (r : ℕ) := by
    let dC := max Q₀.totalDegree (Finset.univ.sup fun r : Fin pkg.e ↦ (Ac r).totalDegree)
    let Lh : HolomorphicHalfSpaceRing F :=
      homogEval dC Q₀ pkg.nn.f₀ pkg.nn.fb * φ * pkg.nn.f₀ ^ (pkg.m * pkg.e)
    let Rh : HolomorphicHalfSpaceRing F :=
      pkg.nn.f₀ ^ D * ∑ r : Fin pkg.e,
        homogEval dC (Ac r) pkg.nn.f₀ pkg.nn.fb * pkg.A ^ (r : ℕ) * pkg.nn.f₀ ^ (pkg.m * (pkg.e - r.1))
    have hfac_any {K : Type} [Field K] [Algebra ℂ K] (ψ : HolomorphicHalfSpaceRing F →ₐ[ℂ] K)
        (hψ0 : ψ pkg.nn.f₀ ≠ 0) :
        ψ (Lh - Rh) = ψ pkg.nn.f₀ ^ (dC + D + pkg.m * pkg.e) *
          (MvPolynomial.eval₂ (algebraMap ℂ K) (fun k ↦ ψ (pkg.nn.fb k) / ψ pkg.nn.f₀) Q₀ *
              (ψ φ / ψ pkg.nn.f₀ ^ D) -
            ∑ r : Fin pkg.e,
              MvPolynomial.eval₂ (algebraMap ℂ K) (fun k ↦ ψ (pkg.nn.fb k) / ψ pkg.nn.f₀) (Ac r) *
                (ψ pkg.A / ψ pkg.nn.f₀ ^ pkg.m) ^ (r : ℕ)) := by
      have hL : ψ Lh = ψ pkg.nn.f₀ ^ (dC + D + pkg.m * pkg.e) *
          (MvPolynomial.eval₂ (algebraMap ℂ K) (fun k ↦ ψ (pkg.nn.fb k) / ψ pkg.nn.f₀) Q₀ *
            (ψ φ / ψ pkg.nn.f₀ ^ D)) := by
        simp only [Lh, map_mul, map_pow, map_homogEval, pow_add]
        rw [homogEval_eq_pow_mul_eval₂ (le_max_left _ _) hψ0]
        dsimp only [dC]; field_simp [pow_ne_zero D hψ0]; ring
      have hR : ψ Rh = ψ pkg.nn.f₀ ^ (dC + D + pkg.m * pkg.e) *
          ∑ r : Fin pkg.e,
            MvPolynomial.eval₂ (algebraMap ℂ K) (fun k ↦ ψ (pkg.nn.fb k) / ψ pkg.nn.f₀) (Ac r) *
              (ψ pkg.A / ψ pkg.nn.f₀ ^ pkg.m) ^ (r : ℕ) := by
        rw [Finset.mul_sum]
        simp only [Rh, map_mul, map_sum, map_pow, map_homogEval, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hdC : (Ac r).totalDegree ≤ dC :=
          (Finset.le_sup (f := fun i : Fin pkg.e ↦ (Ac i).totalDegree) (Finset.mem_univ r)).trans
            (le_max_right _ _)
        rw [homogEval_eq_pow_mul_eval₂ hdC hψ0, div_pow, ← pow_mul, pow_add, pow_add]
        have hp : ψ pkg.nn.f₀ ^ (pkg.m * r.1) * ψ pkg.nn.f₀ ^ (pkg.m * (pkg.e - r.1)) =
            ψ pkg.nn.f₀ ^ (pkg.m * pkg.e) := by
          rw [← pow_add, ← mul_add, Nat.add_sub_cancel' r.2.le]
        have hne : ψ pkg.nn.f₀ ^ (pkg.m * r.1) ≠ 0 := pow_ne_zero _ hψ0
        field_simp [hne]; rw [← hp]; ring
      rw [map_sub, hL, hR, mul_sub]
    obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero_ℂ Dcov.hP
    have hΔBx₀ := hP_to_ΔB hx₀
    have hΔx₀ : MvPolynomial.eval x₀ Δ ≠ 0 := (mul_ne_zero_iff.mp (by simpa [map_mul] using hΔBx₀)).1
    have hBimm_x₀ : MvPolynomial.eval x₀ pkg.nn.B_imm ≠ 0 := fun h0 ↦ by
      obtain ⟨q, hq⟩ := pkg.hB_imm
      exact hΔBx₀ (by simp [hq, map_mul, h0])
    have hinj₀ := injective_roots_of_eval_monicDiscriminant_ne_zero (hsplit x₀ hΔBx₀) hΔx₀
    obtain ⟨W₀, hW₀, α', τ', hdiff₀, hperm₀⟩ := hSheet_local x₀ hΔBx₀ fun i j hij ↦ hinj₀.ne hij
    let j₀ : Fin pkg.e := ⟨0, pkg.he⟩
    let W := W₀ ∩ {x | MvPolynomial.eval x Dcov.P ≠ 0}
    have hW : W ∈ 𝓝 x₀ := Filter.inter_mem hW₀
      ((continuous_mvPoly_eval Dcov.P).continuousAt.eventually_ne hx₀)
    have hpt_info (x) (hx : x ∈ W) :
        let τx := fun w ↦ UpperHalfPlane.ofComplex (τ' x j₀ w)
        pkg.nn.f₀.1 τx ≠ 0 ∧ (fun k ↦ (pkg.nn.fb k).1 τx / pkg.nn.f₀.1 τx) = x ∧
          ∃ j : Fin pkg.e, pkg.A.1 τx / pkg.nn.f₀.1 τx ^ pkg.m = αSheet x j ∧
            φ.1 τx / pkg.nn.f₀.1 τx ^ D = hSheet x j := by
      intro τx
      obtain ⟨σ, hσ⟩ := hperm₀ x hx.1
      obtain ⟨γ, hγ, hγ_eq⟩ := (hσ j₀).2
      have hΔBx := hP_to_ΔB hx.2
      have hne_s := (hSheet_x x hΔBx (σ j₀) ⟨0, Fintype.card_pos⟩).1
      have hinv := pkg.hinv γ⁻¹ (inv_mem hγ) (τSheet x (σ j₀)) hne_s
      have hback : γ⁻¹ • τSheet x (σ j₀) = τx := by rw [← hγ_eq, inv_smul_smul]
      rw [hback] at hinv
      refine ⟨hinv.1, funext fun k ↦ ?_, σ j₀, ?_, ?_⟩
      · rw [hinv.2.1 k, (hSheet_x x hΔBx (σ j₀) k).2.1, mul_div_cancel_right₀ _ hne_s]
      · exact hinv.2.2.trans (hSheet_x x hΔBx (σ j₀) ⟨0, Fintype.card_pos⟩).2.2
      · dsimp only [hSheet]; rw [← hγ_eq]; exact (ratio_eq_of_gamma0_smul hF pkg d hφ hγ τx).symm
    have hLR_zero : Lh - Rh = 0 := hol_eq_zero_of_sheet_vanish pkg hW
      ((hdiff₀ j₀).2.1.mono Set.inter_subset_left)
      (fun x hx ↦ (hdiff₀ j₀).2.2 x hx.1)
      (hpt_info x₀ (mem_of_mem_nhds hW)).1
      (fun x hx ↦ (hpt_info x hx).2.1) hBimm_x₀ fun x hx ↦ by
        obtain ⟨hf0x, hxx, j, hαx, hφx⟩ := hpt_info x hx
        let ev : HolomorphicHalfSpaceRing F →ₐ[ℂ] ℂ :=
          { toFun := fun f ↦ f.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' x j₀ w)),
            map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
            map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
        change ev (Lh - Rh) = 0
        rw [hfac_any ev hf0x]
        have hsub : MvPolynomial.eval x Q₀ * hSheet x j =
            ∑ r : Fin pkg.e, MvPolynomial.eval x (Ac r) * (αSheet x j) ^ (r : ℕ) :=
          (hQ₀_eq x hx.2).2 j
        change _ * (MvPolynomial.eval (fun k ↦ (pkg.nn.fb k).1 _ / pkg.nn.f₀.1 _) Q₀ *
            (φ.1 _ / pkg.nn.f₀.1 _ ^ D) -
          ∑ r : Fin pkg.e, MvPolynomial.eval (fun k ↦ (pkg.nn.fb k).1 _ / pkg.nn.f₀.1 _) (Ac r) *
            (pkg.A.1 _ / pkg.nn.f₀.1 _ ^ pkg.m) ^ (r : ℕ)) = 0
        rw [hxx, hφx, hαx, hsub, sub_self, mul_zero]
    have h0 := congrArg emb hLR_zero
    have hf0' : emb pkg.nn.f₀ ≠ 0 := (map_ne_zero_iff emb (IsFractionRing.injective _ L)).mpr pkg.nn.hf₀_ne
    rw [map_zero, hfac_any emb hf0'] at h0
    have hsub := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hf0'))
    dsimp only [u, α, φ_x, x_frac]; simp only [map_pow]; exact hsub
  have hQ₀x_ne : φ_x Q₀ ≠ 0 := (map_ne_zero_iff φ_x pkg.nn.hx_indep).mpr hQ₀_ne
  have hs' : emb (segreThetaForm M 𝔫 c₀ s) ≠ 0 :=
    (map_ne_zero_iff emb (IsFractionRing.injective _ L)).mpr hs
  have hf0' : emb pkg.nn.f₀ ≠ 0 :=
    (map_ne_zero_iff emb (IsFractionRing.injective _ L)).mpr pkg.nn.hf₀_ne
  let As : Subalgebra ℂ L := Algebra.adjoin ℂ (Set.range fun s' : OrbitBaseSegreCoord M 𝔫 c₀ ↦
    emb (segreThetaForm M 𝔫 c₀ s') / emb (segreThetaForm M 𝔫 c₀ s))
  let y₀ : L := emb pkg.nn.f₀ / emb (segreThetaForm M 𝔫 c₀ s)
  let y : Fin g → L := fun k ↦ emb (pkg.nn.fb k) / emb (segreThetaForm M 𝔫 c₀ s)
  have hy_lin_mem (j : Fin (g + 1)) :
      emb (∑ s', pkg.nn.Λ j s' • segreThetaForm M 𝔫 c₀ s') / emb (segreThetaForm M 𝔫 c₀ s) ∈ As := by
    simp only [map_sum, Finset.sum_div, Algebra.smul_def, map_mul, AlgHom.commutes, mul_div_assoc]
    exact As.sum_mem fun s' _ ↦ As.mul_mem (As.algebraMap_mem _) (Algebra.subset_adjoin ⟨s', rfl⟩)
  have hy₀_mem : y₀ ∈ As := hy_lin_mem 0
  have hy_mem (k : Fin g) : y k ∈ As := hy_lin_mem k.succ
  have hv_eq : emb φ / emb (segreThetaForm M 𝔫 c₀ s ^ D) = u * y₀ ^ D := by
    dsimp only [u, y₀]; rw [map_pow, map_pow, div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero D hf0')]
  refine ⟨?_, ?_⟩
  · -- Part 1: membership in `ℂ(range (orbitK1ToFracℂ M 𝔫 c₀))`.
    let K1 := IntermediateField.adjoin ℂ (Set.range (orbitK1ToFracℂ M 𝔫 c₀))
    have hφ_mem (q : MvPolynomial (Fin g) ℂ) : φ_x q ∈ K1 := by
      induction q using MvPolynomial.induction_on with
      | C c => simp [φ_x]
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | mul_X a k ha =>
        rw [map_mul, show φ_x (MvPolynomial.X k) = x_frac k from MvPolynomial.eval₂Hom_X' _ _ _]
        exact mul_mem ha (OrbitSheetPackage.hx_K1 pkg.nn k)
    have hu_K1 : u ∈ K1 := by
      rw [show u = (∑ r : Fin pkg.e, φ_x (Ac r) * α ^ (r : ℕ)) / φ_x Q₀ from
        (eq_div_iff hQ₀x_ne).mpr (by rw [mul_comm]; exact hu_expr)]
      exact div_mem (sum_mem fun r _ ↦ mul_mem (hφ_mem _) (pow_mem pkg.hα_K1 _)) (hφ_mem Q₀)
    have hAs_le : ∀ z ∈ As, z ∈ K1 := by
      refine Algebra.adjoin_le (S := K1.toSubalgebra) fun _ ⟨s', hs'⟩ ↦ ?_
      rw [← hs']
      obtain ⟨_, heq⟩ := segreThetaForm_div_eq_orbitBaseToFracℂ M 𝔫 c₀ s s' hs
      change algebraMap _ _ _ / algebraMap _ _ _ ∈ K1
      rw [← heq]; exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
    change emb φ / emb (segreThetaForm M 𝔫 c₀ s ^ D) ∈ K1
    rw [hv_eq]; exact mul_mem hu_K1 (pow_mem (hAs_le y₀ hy₀_mem) D)
  · -- Part 2: integrality over `As` via `modCharpoly` and `exists_poly_of_rat_growth`.
    let Pch := modCharpoly pkg.R Ac
    have hPch_monic : Pch.Monic := modCharpoly_monic pkg.R Ac
    have hPch_deg : Pch.natDegree = pkg.e := modCharpoly_natDegree pkg.R Ac
    have hPch_ev : Pch.eval₂ φ_x (φ_x Q₀ * u) = 0 := by
      rw [hu_expr]
      exact modCharpoly_eval₂_eq_zero pkg.he pkg.R pkg.hR_monic pkg.hR_deg Ac φ_x pkg.hR_eval
    obtain ⟨C, hC, hbd⟩ := exists_form_div_f0_pow_bound hF pkg.nn D hφ
    have hcoeff (k : Fin pkg.e) : ∃ rk : MvPolynomial (Fin g) ℂ,
        Pch.coeff k.1 = Q₀ ^ (pkg.e - k.1) * rk ∧ rk.totalDegree ≤ D * (pkg.e - k.1) := by
      refine exists_poly_of_rat_growth (pow_ne_zero _ hQ₀_ne) Dcov.hP
        (C := (pkg.e.choose k.1 : ℝ) * C ^ (pkg.e - k.1)) (by positivity) fun x hx ↦ ?_
      have hΔBx := hP_to_ΔB hx
      have hΔx : MvPolynomial.eval x Δ ≠ 0 := (mul_ne_zero_iff.mp (by simpa [map_mul] using hΔBx)).1
      have hinj := injective_roots_of_eval_monicDiscriminant_ne_zero (hsplit x hΔBx) hΔx
      have hroots (j : Fin pkg.e) : pkg.R.eval₂ (MvPolynomial.eval x) (αSheet x j) = 0 := by
        rw [← Polynomial.eval_map, hsplit x hΔBx, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      have hmap := modCharpoly_map_eq_prod pkg.R pkg.hR_monic pkg.hR_deg Ac
        (MvPolynomial.eval x) (αSheet x) hinj hroots
      have hprod_eq : Pch.map (MvPolynomial.eval x) =
          ∏ j : Fin pkg.e, (Polynomial.X - Polynomial.C (MvPolynomial.eval x Q₀ * hSheet x j)) := by
        rw [hmap]; refine Finset.prod_congr rfl fun j _ ↦ ?_
        exact congrArg (fun z ↦ Polynomial.X - Polynomial.C z) ((hQ₀_eq x hx).2 j).symm
      have hc_eq : MvPolynomial.eval x (Pch.coeff k.1) =
          (∏ j : Fin pkg.e, (Polynomial.X - Polynomial.C (MvPolynomial.eval x Q₀ * hSheet x j))).coeff k.1 := by
        rw [← hprod_eq, Polynomial.coeff_map]
      rw [hc_eq]
      let Bx : ℝ := C * (1 + ∑ i : Fin g, ‖x i‖) ^ D * ‖MvPolynomial.eval x Q₀‖
      have hBx_nn : 0 ≤ Bx := by positivity
      have hj_bd (j : Fin pkg.e) : ‖MvPolynomial.eval x Q₀ * hSheet x j‖ ≤ Bx := by
        have hf0j := (hSheet_x x hΔBx j ⟨0, Fintype.card_pos⟩).1
        have hxj (i : Fin g) : (pkg.nn.fb i).1 (τSheet x j) / pkg.nn.f₀.1 (τSheet x j) = x i := by
          rw [(hSheet_x x hΔBx j i).2.1, mul_div_cancel_right₀ _ hf0j]
        have h1 := hbd (τSheet x j) hf0j
        simp_rw [hxj] at h1
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      have hnc := norm_coeff_prod_X_sub_C_le _ hBx_nn hj_bd k.1
      refine hnc.trans_eq ?_
      simp only [Bx, mul_pow, ← pow_mul, map_pow, norm_pow]; ring
    choose rk hrk_eq hrk_deg using hcoeff
    let cA (k : Fin pkg.e) : As :=
      ⟨homogEval (D * (pkg.e - k.1)) (rk k) y₀ y,
        homogEval_mem_subalgebra As _ _ hy₀_mem hy_mem⟩
    let Qm : As[X] := Polynomial.X ^ pkg.e + ∑ k : Fin pkg.e, Polynomial.C (cA k) * Polynomial.X ^ k.1
    have hQm_monic : Qm.Monic := by
      have hsum_deg : (∑ k : Fin pkg.e, Polynomial.C (cA k) * Polynomial.X ^ k.1).degree <
          (Polynomial.X ^ pkg.e : As[X]).degree := by
        rw [Polynomial.degree_X_pow]
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe pkg.e)).mpr fun k _ ↦ ?_
        exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr k.2)
      exact (Polynomial.monic_X_pow pkg.e).add_of_left hsum_deg
    refine ⟨Qm, hQm_monic, ?_⟩
    have hu_monic : u ^ pkg.e + ∑ k : Fin pkg.e, φ_x (rk k) * u ^ k.1 = 0 := by
      refine mul_left_cancel₀ (pow_ne_zero pkg.e hQ₀x_ne) ?_
      rw [mul_zero, mul_add, ← mul_pow, Finset.mul_sum]
      have hterm (k : Fin pkg.e) :
          φ_x Q₀ ^ pkg.e * (φ_x (rk k) * u ^ k.1) =
            φ_x (Pch.coeff k.1) * (φ_x Q₀ * u) ^ k.1 := by
        rw [hrk_eq k, map_mul, map_pow, mul_pow]
        have hp : φ_x Q₀ ^ (pkg.e - k.1) * φ_x Q₀ ^ k.1 = φ_x Q₀ ^ pkg.e := by
          rw [← pow_add, Nat.sub_add_cancel k.2.le]
        rw [← hp]; ring
      rw [Finset.sum_congr rfl (fun k _ ↦ hterm k)]
      rw [Polynomial.eval₂_eq_sum_range' _ (n := pkg.e + 1) (by rw [hPch_deg]; exact Nat.lt_succ_self _),
        Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range,
        show Pch.coeff pkg.e = 1 from hPch_deg ▸ hPch_monic.leadingCoeff, map_one, one_mul, add_comm] at hPch_ev
      exact hPch_ev
    have hQm_ev {R₀ : Type} [CommRing R₀] (f : R₀ →+* L) (v : L) (c : Fin pkg.e → R₀) :
        (Polynomial.X ^ pkg.e + ∑ k : Fin pkg.e, Polynomial.C (c k) * Polynomial.X ^ k.1).eval₂ f v =
          v ^ pkg.e + ∑ k : Fin pkg.e, f (c k) * v ^ k.1 := by
      change Polynomial.eval₂RingHom f v _ = _
      simp [map_add, map_sum, map_mul, map_pow]
    change Qm.eval₂ (algebraMap As L) (emb φ / emb (segreThetaForm M 𝔫 c₀ s ^ D)) = 0
    rw [hv_eq, hQm_ev]
    have hy₀_ne : y₀ ≠ 0 := div_ne_zero hf0' hs'
    have hy_div : (fun i : Fin g ↦ y i / y₀) = x_frac := by
      funext i; exact div_div_div_cancel_right₀ hs' _ _
    have hterm (k : Fin pkg.e) :
        (cA k).1 * (u * y₀ ^ D) ^ k.1 = y₀ ^ (D * pkg.e) * (φ_x (rk k) * u ^ k.1) := by
      change homogEval (D * (pkg.e - k.1)) (rk k) y₀ y * _ = _
      rw [homogEval_eq_pow_mul_eval₂ (hrk_deg k) hy₀_ne, hy_div, mul_pow, ← pow_mul]
      have hp : y₀ ^ (D * (pkg.e - k.1)) * y₀ ^ (D * k.1) = y₀ ^ (D * pkg.e) := by
        rw [← pow_add, ← mul_add, Nat.sub_add_cancel k.2.le]
      change y₀ ^ (D * (pkg.e - k.1)) * φ_x (rk k) * (u ^ k.1 * y₀ ^ (D * k.1)) = _
      rw [← hp]; ring
    change (u * y₀ ^ D) ^ pkg.e + ∑ k : Fin pkg.e, (cA k).1 * (u * y₀ ^ D) ^ k.1 = 0
    rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), mul_pow, ← pow_mul, mul_comm (u ^ pkg.e),
      ← Finset.mul_sum, ← mul_add, hu_monic, mul_zero]

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
