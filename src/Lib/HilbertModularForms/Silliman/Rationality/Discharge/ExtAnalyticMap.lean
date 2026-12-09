module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtCuspEscape
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtOverlapRatio
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartDensity
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SubgroupKoecher
public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupModularRing
import Lib.HilbertModularForms.Silliman.Rationality.RatioStabilizer
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Analytic Evaluation `an_ext` and `pkg.Γ₀`-Character Cancellation (`ExtAnalyticMap`)

1. `extIndexInOne ep`: positive index `[GammaPrincipal P 1 cl : extThetaLevelGroup ep]`
   and `pow_extIndexInOne_mem_extThetaLevelGroup`.
2. `exists_slash_const_of_mem_Γ₀`: for any `pkg : ExtSheetPackage ep` and `γ ∈ pkg.Γ₀`,
   every `rmExtNullForm ep a`, `pkg.f₀`, `pkg.f_basis k` transforms under `slash W₀ γ` by the
   same scalar `c_γ : ℂ` with `c_γ ^ extIndexInOne ep = 1`.
3. `an_ext_sub` (into `ClassicalSubgroupForms (extThetaLevelGroup ep) (D * W₀)`) and `an_ext`
   (into `ClassicalSubgroupForms pkg.Γ₀ (extIndexInOne ep * d * W₀)`), both `ℂ`-linear & injective.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits NumberField NumberField.InfinitePlace
  Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section SlashCharacter

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

omit [NumberField.IsTotallyReal F] in
private lemma holomorphic_eq_of_eqOn_ne_zero {f g : HolomorphicHalfSpaceRing F}
    {u : HolomorphicHalfSpaceRing F} (hu : u ≠ 0) (heq : ∀ τ, u.1 τ ≠ 0 → f.1 τ = g.1 τ) :
    f = g := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  have hdiff : f - g = 0 := by
    by_contra h0
    obtain ⟨τ, hτ⟩ := Function.ne_iff.mp (Subtype.coe_injective.ne (mul_ne_zero hu h0))
    have h1 : u.1 τ ≠ 0 := fun h ↦ hτ (by change u.1 τ * (f - g).1 τ = 0; rw [h, zero_mul])
    have h2 : (f - g).1 τ ≠ 0 := fun h ↦ hτ (by change u.1 τ * (f - g).1 τ = 0; rw [h, mul_zero])
    exact h2 (sub_eq_zero.mpr (heq τ h1))
  exact sub_eq_zero.mp hdiff

private def slash_holomorphic_ring (w : ℤ) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (f : HolomorphicHalfSpaceRing F) : HolomorphicHalfSpaceRing F :=
  ⟨slash w γ f.1, f.2.slash w hγ⟩

/-- Finite normal index `E_G := [GammaPrincipal P 1 cl : extThetaLevelGroup ep]`. -/
def extIndexInOne (ep : ExtParams P 𝔫 cl) : ℕ :=
  Nat.card (GammaPrincipal P 1 cl ⧸ (extThetaLevelGroup ep).subgroupOf (GammaPrincipal P 1 cl))

theorem extIndexInOne_pos (ep : ExtParams P 𝔫 cl) : 0 < extIndexInOne ep := by
  have : ((extThetaLevelGroup ep).subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex :=
    finiteIndex_extThetaLevelGroup_in_one ep
  exact Nat.card_pos

instance instNormalExtInOne (ep : ExtParams P 𝔫 cl) :
    ((extThetaLevelGroup ep).subgroupOf (GammaPrincipal P 1 cl)).Normal :=
  { conj_mem := fun ⟨_, _⟩ hn ⟨_, hg⟩ ↦ conj_mem_extThetaLevelGroup ep hg hn }

theorem pow_extIndexInOne_mem_extThetaLevelGroup (ep : ExtParams P 𝔫 cl) {γ : GL (Fin 2) F}
    (hγ : γ ∈ GammaPrincipal P 1 cl) :
    γ ^ extIndexInOne ep ∈ extThetaLevelGroup ep := by
  have : ((extThetaLevelGroup ep).subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex :=
    finiteIndex_extThetaLevelGroup_in_one ep
  let N := (extThetaLevelGroup ep).subgroupOf (GammaPrincipal P 1 cl)
  have : Finite (GammaPrincipal P 1 cl ⧸ N) := inferInstance
  let hfin : Fintype (GammaPrincipal P 1 cl ⧸ N) := Fintype.ofFinite _
  have h1 : (QuotientGroup.mk ⟨γ, hγ⟩ : GammaPrincipal P 1 cl ⧸ N) ^ extIndexInOne ep = 1 := by
    dsimp only [extIndexInOne]; rw [Nat.card_eq_fintype_card]; exact @pow_card_eq_one _ _ hfin _
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
  exact h1

private def halfSpaceEvalAlg (τ : HilbertHalfSpace F) : HolomorphicHalfSpaceRing F →ₐ[ℂ] ℂ where
  toFun g := g.1 τ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma rmExtNull_lhs_rhs_eval {R : Type*} [Field R] [Algebra ℂ R]
    (ep : ExtParams P 𝔫 cl) (pkg : ExtSheetPackage ep) (a : ExtIndex ep)
    (φ : HolomorphicHalfSpaceRing F →ₐ[ℂ] R) (hf₀_nz : φ pkg.f₀ ≠ 0) :
    let D_N : ℕ := (pkg.N_prim a).support.sup fun n ↦ ((pkg.N_prim a).coeff n).totalDegree
    let G_D := mvpolyClearDen pkg.f_basis (fun _ ↦ pkg.f₀) (pkg.D_prim a) (pkg.D_prim a).totalDegree
    let lhsR : HolomorphicHalfSpaceRing F :=
      (pkg.f₀ ^ (pkg.N_prim a).natDegree) ^ pkg.m_prim *
        (pkg.f₀ ^ D_N) ^ Fintype.card (InfinitePlace F) *
        G_D * rmExtNullForm ep a
    let rhsR : HolomorphicHalfSpaceRing F :=
      (pkg.f₀ ^ (pkg.D_prim a).totalDegree) ^ Fintype.card (InfinitePlace F) * pkg.f₀ *
        ∑ n ∈ (pkg.N_prim a).support,
          mvpolyClearDen pkg.f_basis (fun _ ↦ pkg.f₀) ((pkg.N_prim a).coeff n) D_N *
            pkg.A_prim ^ n * (pkg.f₀ ^ pkg.m_prim) ^ ((pkg.N_prim a).natDegree - n)
    let x := fun k ↦ φ (pkg.f_basis k) / φ pkg.f₀
    let α := φ pkg.A_prim / φ (pkg.f₀ ^ pkg.m_prim)
    let fac := (φ pkg.f₀ ^ (pkg.N_prim a).natDegree) ^ pkg.m_prim *
      (φ pkg.f₀ ^ D_N) ^ Fintype.card (InfinitePlace F) *
      ((φ pkg.f₀ ^ (pkg.D_prim a).totalDegree) ^ Fintype.card (InfinitePlace F) * φ pkg.f₀)
    φ lhsR = fac * (MvPolynomial.eval₂Hom (algebraMap ℂ R) x (pkg.D_prim a) *
        (φ (rmExtNullForm ep a) / φ pkg.f₀)) ∧
      φ rhsR = fac * (pkg.N_prim a).eval₂ (MvPolynomial.eval₂Hom (algebraMap ℂ R) x) α := by
  intro D_N G_D lhsR rhsR x α fac
  have hx (k) : φ pkg.f₀ * x k = φ (pkg.f_basis k) := mul_div_cancel₀ _ hf₀_nz
  have hα : φ (pkg.f₀ ^ pkg.m_prim) * α = φ pkg.A_prim :=
    mul_div_cancel₀ _ (by rw [map_pow]; exact pow_ne_zero pkg.m_prim hf₀_nz)
  refine ⟨?_, ?_⟩
  · dsimp only [lhsR, G_D, fac]
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
      map_mvpolyClearDen φ pkg.f_basis (fun _ ↦ pkg.f₀) x hx (pkg.D_prim a) le_rfl]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdiv : MvPolynomial.eval₂Hom (algebraMap ℂ R) x (pkg.D_prim a) * φ (rmExtNullForm ep a) =
        φ pkg.f₀ * (MvPolynomial.eval₂Hom (algebraMap ℂ R) x (pkg.D_prim a) *
          (φ (rmExtNullForm ep a) / φ pkg.f₀)) := by
      rw [mul_left_comm, mul_div_cancel₀ _ hf₀_nz]
    let C := (φ pkg.f₀ ^ (pkg.N_prim a).natDegree) ^ pkg.m_prim *
      (φ pkg.f₀ ^ D_N) ^ Fintype.card (InfinitePlace F) *
      (φ pkg.f₀ ^ (pkg.D_prim a).totalDegree) ^ Fintype.card (InfinitePlace F)
    calc (φ pkg.f₀ ^ (pkg.N_prim a).natDegree) ^ pkg.m_prim *
            (φ pkg.f₀ ^ D_N) ^ Fintype.card (InfinitePlace F) *
            ((φ pkg.f₀ ^ (pkg.D_prim a).totalDegree) ^ Fintype.card (InfinitePlace F) *
              MvPolynomial.eval₂Hom (algebraMap ℂ R) x (pkg.D_prim a)) *
            φ (rmExtNullForm ep a)
        = C * (MvPolynomial.eval₂Hom (algebraMap ℂ R) x (pkg.D_prim a) * φ (rmExtNullForm ep a)) := by
            dsimp only [C]; ring
      _ = C * (φ pkg.f₀ * (MvPolynomial.eval₂Hom (algebraMap ℂ R) x (pkg.D_prim a) *
            (φ (rmExtNullForm ep a) / φ pkg.f₀))) := by rw [hdiv]
      _ = fac * (MvPolynomial.eval₂Hom (algebraMap ℂ R) x (pkg.D_prim a) *
            (φ (rmExtNullForm ep a) / φ pkg.f₀)) := by dsimp only [C, fac]; ring
  · dsimp only [rhsR, fac]
    rw [map_mul, map_mul, map_pow, map_pow, map_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_le : n ≤ (pkg.N_prim a).natDegree := Polynomial.le_natDegree_of_mem_supp _ hn
    have hdn : ((pkg.N_prim a).coeff n).totalDegree ≤ D_N :=
      Finset.le_sup (f := fun j ↦ ((pkg.N_prim a).coeff j).totalDegree) hn
    rw [map_mul, map_mul, map_pow, map_pow,
      map_mvpolyClearDen φ pkg.f_basis (fun _ ↦ pkg.f₀) x hx ((pkg.N_prim a).coeff n) hdn, ← hα, mul_pow]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow_m : φ (pkg.f₀ ^ pkg.m_prim) ^ n * φ (pkg.f₀ ^ pkg.m_prim) ^ ((pkg.N_prim a).natDegree - n) =
        (φ pkg.f₀ ^ (pkg.N_prim a).natDegree) ^ pkg.m_prim := by
      rw [← pow_add, Nat.add_sub_cancel' hn_le, map_pow, ← pow_mul, ← pow_mul, mul_comm pkg.m_prim]
    calc (φ pkg.f₀ ^ (pkg.D_prim a).totalDegree) ^ Fintype.card (InfinitePlace F) * φ pkg.f₀ *
            ((φ pkg.f₀ ^ D_N) ^ Fintype.card (InfinitePlace F) *
              MvPolynomial.eval₂Hom (algebraMap ℂ R) x ((pkg.N_prim a).coeff n) *
              (φ (pkg.f₀ ^ pkg.m_prim) ^ n * α ^ n) *
              φ (pkg.f₀ ^ pkg.m_prim) ^ ((pkg.N_prim a).natDegree - n))
        = (φ (pkg.f₀ ^ pkg.m_prim) ^ n * φ (pkg.f₀ ^ pkg.m_prim) ^ ((pkg.N_prim a).natDegree - n)) *
            (φ pkg.f₀ ^ D_N) ^ Fintype.card (InfinitePlace F) *
            ((φ pkg.f₀ ^ (pkg.D_prim a).totalDegree) ^ Fintype.card (InfinitePlace F) * φ pkg.f₀) *
            (MvPolynomial.eval₂Hom (algebraMap ℂ R) x ((pkg.N_prim a).coeff n) * α ^ n) := by ring
      _ = _ := by rw [hpow_m]

private lemma rmExtNull_ratio_inv_of_sheetPkg (ep : ExtParams P 𝔫 cl) (pkg : ExtSheetPackage ep)
    {γ : GL (Fin 2) F} (hγ : γ ∈ pkg.Γ₀) (a : ExtIndex ep) :
    let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
    let G_D := mvpolyClearDen pkg.f_basis (fun _ ↦ pkg.f₀) (pkg.D_prim a) (pkg.D_prim a).totalDegree
    G_D ≠ 0 ∧ ∀ τ, (pkg.f₀ * G_D).1 τ ≠ 0 →
      (rmExtNullForm ep a).1 (γ • τ) / pkg.f₀.1 (γ • τ) = (rmExtNullForm ep a).1 τ / pkg.f₀.1 τ := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let G_D := mvpolyClearDen pkg.f_basis (fun _ ↦ pkg.f₀) (pkg.D_prim a) (pkg.D_prim a).totalDegree
  have hGD_ne : G_D ≠ 0 := mvpoly_nonzero_on_halfSpace pkg.hf₀_ne pkg.hx_indep (pkg.hDN a).1
  refine ⟨hGD_ne, fun τ hτ ↦ ?_⟩
  have hf₀_τ : pkg.f₀.1 τ ≠ 0 := fun h ↦ hτ (by change pkg.f₀.1 τ * G_D.1 τ = 0; rw [h, zero_mul])
  have hGD_τ : G_D.1 τ ≠ 0 := fun h ↦ hτ (by change pkg.f₀.1 τ * G_D.1 τ = 0; rw [h, mul_zero])
  have hD_τ : MvPolynomial.eval (fun k ↦ (pkg.f_basis k).1 τ / pkg.f₀.1 τ) (pkg.D_prim a) ≠ 0 := by
    have h := mvpolyClearDen_eval_halfSpace pkg.f_basis pkg.f₀ (pkg.D_prim a) hf₀_τ
    intro h0; apply hGD_τ; dsimp only [G_D]; rw [h, h0, mul_zero]
  have hinv := pkg.hinv γ hγ τ hf₀_τ
  let D_N : ℕ := (pkg.N_prim a).support.sup fun n ↦ ((pkg.N_prim a).coeff n).totalDegree
  let lhsR : HolomorphicHalfSpaceRing F :=
    (pkg.f₀ ^ (pkg.N_prim a).natDegree) ^ pkg.m_prim *
      (pkg.f₀ ^ D_N) ^ Fintype.card (InfinitePlace F) *
      G_D * rmExtNullForm ep a
  let rhsR : HolomorphicHalfSpaceRing F :=
    (pkg.f₀ ^ (pkg.D_prim a).totalDegree) ^ Fintype.card (InfinitePlace F) * pkg.f₀ *
      ∑ n ∈ (pkg.N_prim a).support,
        mvpolyClearDen pkg.f_basis (fun _ ↦ pkg.f₀) ((pkg.N_prim a).coeff n) D_N *
          pkg.A_prim ^ n * (pkg.f₀ ^ pkg.m_prim) ^ ((pkg.N_prim a).natDegree - n)
  have heq_ring : lhsR = rhsR := IsFractionRing.injective (HolomorphicHalfSpaceRing F) _ <| by
    let φH : HolomorphicHalfSpaceRing F →ₐ[ℂ] FractionRing (HolomorphicHalfSpaceRing F) :=
      IsScalarTower.toAlgHom ℂ _ _
    have hf₀_nz : φH pkg.f₀ ≠ 0 := fun h ↦
      pkg.hf₀_ne ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
    obtain ⟨hL, hR⟩ := rmExtNull_lhs_rhs_eval ep pkg a φH hf₀_nz
    change φH lhsR = φH rhsR
    rw [hL, hR]; congr 1
    exact (pkg.hDN a).2
  have heval (τ' : HilbertHalfSpace F) (hf₀' : pkg.f₀.1 τ' ≠ 0) :
      MvPolynomial.eval (fun k ↦ (pkg.f_basis k).1 τ' / pkg.f₀.1 τ') (pkg.D_prim a) *
          ((rmExtNullForm ep a).1 τ' / pkg.f₀.1 τ') =
        (pkg.N_prim a).eval₂ (MvPolynomial.eval (fun k ↦ (pkg.f_basis k).1 τ' / pkg.f₀.1 τ'))
          (pkg.A_prim.1 τ' / pkg.f₀.1 τ' ^ pkg.m_prim) := by
    let ev := halfSpaceEvalAlg τ'
    have hf₀'_ev : ev pkg.f₀ ≠ 0 := hf₀'
    obtain ⟨hL, hR⟩ := rmExtNull_lhs_rhs_eval ep pkg a ev hf₀'_ev
    have h0 := congrArg ev heq_ring
    change ev lhsR = ev rhsR at h0
    rw [hL, hR] at h0
    have hfac_ne : (ev pkg.f₀ ^ (pkg.N_prim a).natDegree) ^ pkg.m_prim *
        (ev pkg.f₀ ^ D_N) ^ Fintype.card (InfinitePlace F) *
        ((ev pkg.f₀ ^ (pkg.D_prim a).totalDegree) ^ Fintype.card (InfinitePlace F) * ev pkg.f₀) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hf₀')) (pow_ne_zero _ (pow_ne_zero _ hf₀')))
        (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hf₀')) hf₀')
    exact mul_left_cancel₀ hfac_ne h0
  have he1 := heval τ hf₀_τ
  have he2 := heval (γ • τ) hinv.1
  have hfun_x : (fun k ↦ (pkg.f_basis k).1 (γ • τ) / pkg.f₀.1 (γ • τ)) =
      fun k ↦ (pkg.f_basis k).1 τ / pkg.f₀.1 τ := funext hinv.2.1
  rw [hfun_x, hinv.2.2, ← he1] at he2
  exact mul_left_cancel₀ hD_τ he2

theorem exists_slash_const_of_mem_Γ₀ (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl)
    (pkg : ExtSheetPackage ep) {γ : GL (Fin 2) F} (hγ : γ ∈ pkg.Γ₀) :
    let w0 : ℤ := ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)
    ∃ c_γ : ℂ, c_γ ^ extIndexInOne ep = 1 ∧
      (∀ τ, slash w0 γ pkg.f₀.1 τ = c_γ * pkg.f₀.1 τ) ∧
      (∀ k, ∀ τ, slash w0 γ (pkg.f_basis k).1 τ = c_γ * (pkg.f_basis k).1 τ) ∧
      (∀ a : ExtIndex ep, ∀ τ, slash w0 γ (rmExtNullForm ep a).1 τ =
        c_γ * (rmExtNullForm ep a).1 τ) := by
  intro w0
  have _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  have hγ_pos : γ ∈ GL2Plus F := (pkg.hΓ₀G hγ).1
  let sf₀ := slash_holomorphic_ring w0 hγ_pos pkg.f₀
  let sfb := fun k ↦ slash_holomorphic_ring w0 hγ_pos (pkg.f_basis k)
  have hrel (k : Fin (Fintype.card (InfinitePlace F))) : sfb k * pkg.f₀ = sf₀ * pkg.f_basis k := by
    refine holomorphic_eq_of_eqOn_ne_zero pkg.hf₀_ne fun τ hτ ↦ ?_
    have hinv := pkg.hinv γ hγ τ hτ
    have haf : automorphyFactor w0 γ τ ≠ 0 := automorphyFactor_ne_zero_of_gl w0 γ τ
    have hsf₀ : sf₀.1 τ ≠ 0 := by
      change slash w0 γ pkg.f₀.1 τ ≠ 0; exact mul_ne_zero haf hinv.1
    change (sfb k).1 τ * pkg.f₀.1 τ = sf₀.1 τ * (pkg.f_basis k).1 τ
    have hr : slash w0 γ (pkg.f_basis k).1 τ / slash w0 γ pkg.f₀.1 τ =
        (pkg.f_basis k).1 τ / pkg.f₀.1 τ := by
      dsimp only [slash]; rw [mul_div_mul_left _ _ haf]; exact hinv.2.1 k
    change (sfb k).1 τ / sf₀.1 τ = (pkg.f_basis k).1 τ / pkg.f₀.1 τ at hr
    rw [div_eq_div_iff hsf₀ hτ] at hr; exact hr.trans (mul_comm _ _)
  have hrel_kk (k₁ k₂ : Fin (Fintype.card (InfinitePlace F))) :
      sfb k₁ * pkg.f_basis k₂ = sfb k₂ * pkg.f_basis k₁ :=
    mul_right_cancel₀ pkg.hf₀_ne <| calc
      (sfb k₁ * pkg.f_basis k₂) * pkg.f₀ = (sfb k₁ * pkg.f₀) * pkg.f_basis k₂ := by ring
      _ = (sf₀ * pkg.f_basis k₁) * pkg.f_basis k₂ := by rw [hrel k₁]
      _ = (sf₀ * pkg.f_basis k₂) * pkg.f_basis k₁ := by ring
      _ = (sfb k₂ * pkg.f₀) * pkg.f_basis k₁ := by rw [← hrel k₂]
      _ = (sfb k₂ * pkg.f_basis k₁) * pkg.f₀ := by ring
  let φ_fun (τ : HilbertHalfSpace F) : ℂ :=
    if h₀ : pkg.f₀.1 τ ≠ 0 then sf₀.1 τ / pkg.f₀.1 τ
    else let k := Classical.choose ((pkg.hno_common τ).resolve_left h₀)
      (sfb k).1 τ / (pkg.f_basis k).1 τ
  have hφ_on_f₀ : ∀ {τ}, pkg.f₀.1 τ ≠ 0 → φ_fun τ = sf₀.1 τ / pkg.f₀.1 τ := fun h ↦ by
    dsimp only [φ_fun]; split_ifs; rfl
  have hφ_on_fk : ∀ {k τ}, (pkg.f_basis k).1 τ ≠ 0 → φ_fun τ = (sfb k).1 τ / (pkg.f_basis k).1 τ := by
    intro k τ hk
    by_cases h₀ : pkg.f₀.1 τ ≠ 0
    · rw [hφ_on_f₀ h₀, div_eq_div_iff h₀ hk]
      exact congrArg (fun g : HolomorphicHalfSpaceRing F ↦ g.1 τ) (hrel k).symm
    · dsimp only [φ_fun]; split_ifs
      let k' := Classical.choose ((pkg.hno_common τ).resolve_left h₀)
      have hk' : (pkg.f_basis k').1 τ ≠ 0 :=
        Classical.choose_spec ((pkg.hno_common τ).resolve_left h₀)
      rw [div_eq_div_iff hk' hk]
      exact congrArg (fun g : HolomorphicHalfSpaceRing F ↦ g.1 τ) (hrel_kk k' k)
  have hφ_hol : IsHolomorphic φ_fun := fun z₀ hz₀ ↦ by
    let τ₀ : HilbertHalfSpace F := fun p ↦ UpperHalfPlane.ofComplex (z₀ p)
    rcases pkg.hno_common τ₀ with h₀ | ⟨k, hk⟩
    · let fn1 : (InfinitePlace F → ℂ) → ℂ := fun z ↦ sf₀.1 (fun p ↦ UpperHalfPlane.ofComplex (z p))
      let fn2 : (InfinitePlace F → ℂ) → ℂ := fun z ↦ pkg.f₀.1 (fun p ↦ UpperHalfPlane.ofComplex (z p))
      have h₀' : fn2 z₀ ≠ 0 := h₀
      have hcont : ContinuousAt fn2 z₀ :=
        ((pkg.f₀.2 z₀ hz₀).differentiableAt (isOpen_halfSpaceSet.mem_nhds hz₀)).continuousAt
      have hdiff : DifferentiableWithinAt ℂ (fun z ↦ fn1 z * (fn2 z)⁻¹) (halfSpaceSet F) z₀ :=
        (sf₀.2 z₀ hz₀ : DifferentiableWithinAt ℂ fn1 (halfSpaceSet F) z₀).mul
          ((pkg.f₀.2 z₀ hz₀ : DifferentiableWithinAt ℂ fn2 (halfSpaceSet F) z₀).inv h₀')
      refine hdiff.congr_of_eventuallyEq (nhdsWithin_le_nhds ?_)
        (by rw [hφ_on_f₀ h₀, div_eq_mul_inv])
      filter_upwards [hcont.eventually_ne h₀] with z hz_ne
      rw [hφ_on_f₀ hz_ne, div_eq_mul_inv]
    · let fn1 : (InfinitePlace F → ℂ) → ℂ := fun z ↦ (sfb k).1 (fun p ↦ UpperHalfPlane.ofComplex (z p))
      let fn2 : (InfinitePlace F → ℂ) → ℂ := fun z ↦ (pkg.f_basis k).1 (fun p ↦ UpperHalfPlane.ofComplex (z p))
      have hk' : fn2 z₀ ≠ 0 := hk
      have hcont : ContinuousAt fn2 z₀ :=
        (((pkg.f_basis k).2 z₀ hz₀).differentiableAt (isOpen_halfSpaceSet.mem_nhds hz₀)).continuousAt
      have hdiff : DifferentiableWithinAt ℂ (fun z ↦ fn1 z * (fn2 z)⁻¹) (halfSpaceSet F) z₀ :=
        ((sfb k).2 z₀ hz₀ : DifferentiableWithinAt ℂ fn1 (halfSpaceSet F) z₀).mul
          (((pkg.f_basis k).2 z₀ hz₀ : DifferentiableWithinAt ℂ fn2 (halfSpaceSet F) z₀).inv hk')
      refine hdiff.congr_of_eventuallyEq (nhdsWithin_le_nhds ?_)
        (by rw [hφ_on_fk hk, div_eq_mul_inv])
      filter_upwards [hcont.eventually_ne hk] with z hz_ne
      rw [hφ_on_fk hz_ne, div_eq_mul_inv]
  have hφ_inv : ∀ γ' ∈ extThetaLevelGroup ep, slash 0 γ' φ_fun = φ_fun := fun γ' hγ' ↦ by
    have hγ'_pos : γ' ∈ GL2Plus F := (extThetaLevelGroup_le_one ep hγ').1
    let φ_ring : HolomorphicHalfSpaceRing F := ⟨φ_fun, hφ_hol⟩
    have heq := holomorphic_eq_of_eqOn_ne_zero (f := slash_holomorphic_ring 0 hγ'_pos φ_ring)
        (g := φ_ring) pkg.hf₀_ne fun τ hτ ↦ by
      have hconj : γ * γ' * γ⁻¹ ∈ extThetaLevelGroup ep := by
        simpa [mul_assoc] using conj_mem_extThetaLevelGroup ep (pkg.hΓ₀G hγ) hγ'
      have hf0_sl : slash w0 γ' pkg.f₀.1 τ = pkg.f₀.1 τ :=
        congr_fun ((mem_classicalSubgroupForms_iff.mp pkg.hf₀_mem).1 γ' hγ') τ
      have hne' : pkg.f₀.1 (γ' • τ) ≠ 0 := fun h0 ↦
        hτ (by rw [← hf0_sl]; simp [slash, h0])
      have hconj_eq : slash w0 (γ * γ' * γ⁻¹) pkg.f₀.1 = pkg.f₀.1 :=
        (mem_classicalSubgroupForms_iff.mp pkg.hf₀_mem).1 _ hconj
      have hconj_sl : slash w0 γ' sf₀.1 = sf₀.1 := by
        change slash w0 γ' (slash w0 γ pkg.f₀.1) = slash w0 γ pkg.f₀.1
        rw [← slash_mul w0 hγ_pos hγ'_pos, show γ * γ' = (γ * γ' * γ⁻¹) * γ by group,
          slash_mul w0 (extThetaLevelGroup_le_one ep hconj).1 hγ_pos, hconj_eq]
      have hsf_sl := congr_fun hconj_sl τ
      dsimp only [φ_ring, slash_holomorphic_ring]
      change slash 0 γ' φ_fun τ = φ_fun τ
      have hzero : slash 0 γ' φ_fun τ = φ_fun (γ' • τ) := by
        simp [slash, automorphyFactor, detNormFactor]
      rw [hzero, hφ_on_f₀ hne', hφ_on_f₀ hτ]
      have haf := automorphyFactor_ne_zero_of_gl w0 γ' τ
      change slash w0 γ pkg.f₀.1 (γ' • τ) / pkg.f₀.1 (γ' • τ) = _
      rw [← mul_div_mul_left _ _ haf]
      change slash w0 γ' sf₀.1 τ / slash w0 γ' pkg.f₀.1 τ = _
      rw [hsf_sl, hf0_sl]
    exact congrArg Subtype.val heq
  have hφ_form : φ_fun ∈ ClassicalSubgroupForms (extThetaLevelGroup ep) 0 :=
    koecher_mem_classicalSubgroupForms_of_finiteIndex hF P cl (extThetaLevelGroup_le_one ep)
      (finiteIndex_extThetaLevelGroup_in_one ep) hφ_hol hφ_inv
  have : FiniteDimensional ℂ (ClassicalSubgroupForms (extThetaLevelGroup ep) 0) :=
    (hasSubpolyGrowth_extThetaLevelGroup ep).finiteDim 0
  obtain ⟨c_γ, hc_γ⟩ := exists_eq_const_of_mem_classicalSubgroupForms_zero hφ_form
  have hf₀_sl : sf₀ = c_γ • pkg.f₀ := holomorphic_eq_of_eqOn_ne_zero pkg.hf₀_ne fun τ hτ ↦ by
    have h1 := hφ_on_f₀ hτ
    rw [hc_γ] at h1
    dsimp only at h1
    change sf₀.1 τ = c_γ * pkg.f₀.1 τ
    exact (div_eq_iff hτ).mp h1.symm
  have hfk_sl (k : Fin (Fintype.card (InfinitePlace F))) : sfb k = c_γ • pkg.f_basis k :=
    mul_right_cancel₀ pkg.hf₀_ne <| by
      rw [hrel k, hf₀_sl]; ext τ; simp [mul_comm]
  have ha_sl (a : ExtIndex ep) :
      slash_holomorphic_ring w0 hγ_pos (rmExtNullForm ep a) = c_γ • rmExtNullForm ep a := by
    obtain ⟨hGD_ne, hGD_eq⟩ := rmExtNull_ratio_inv_of_sheetPkg ep pkg hγ a
    let G_D := mvpolyClearDen pkg.f_basis (fun _ ↦ pkg.f₀) (pkg.D_prim a) (pkg.D_prim a).totalDegree
    have hmul : slash_holomorphic_ring w0 hγ_pos (rmExtNullForm ep a) * pkg.f₀ =
        (c_γ • rmExtNullForm ep a) * pkg.f₀ :=
      holomorphic_eq_of_eqOn_ne_zero (mul_ne_zero pkg.hf₀_ne hGD_ne) fun τ hτ ↦ by
        have hf₀_τ : pkg.f₀.1 τ ≠ 0 := fun h ↦ hτ (by change pkg.f₀.1 τ * G_D.1 τ = 0; rw [h, zero_mul])
        have hinv := pkg.hinv γ hγ τ hf₀_τ
        have haf := automorphyFactor_ne_zero_of_gl w0 γ τ
        have h1 : slash w0 γ (rmExtNullForm ep a).1 τ / slash w0 γ pkg.f₀.1 τ =
            (rmExtNullForm ep a).1 τ / pkg.f₀.1 τ := by
          dsimp only [slash]; rw [mul_div_mul_left _ _ haf]; exact hGD_eq τ hτ
        have hsf0 : sf₀.1 τ = c_γ * pkg.f₀.1 τ := by
          simpa using congrArg (fun g : HolomorphicHalfSpaceRing F ↦ g.1 τ) hf₀_sl
        change slash w0 γ (rmExtNullForm ep a).1 τ * pkg.f₀.1 τ =
          (c_γ * (rmExtNullForm ep a).1 τ) * pkg.f₀.1 τ
        have hsf0_nz : slash w0 γ pkg.f₀.1 τ ≠ 0 := mul_ne_zero haf hinv.1
        rw [div_eq_div_iff hsf0_nz hf₀_τ] at h1
        change slash w0 γ (rmExtNullForm ep a).1 τ * pkg.f₀.1 τ =
          (rmExtNullForm ep a).1 τ * slash w0 γ pkg.f₀.1 τ at h1
        rw [h1, show slash w0 γ pkg.f₀.1 τ = sf₀.1 τ from rfl, hsf0]; ring
    exact mul_right_cancel₀ pkg.hf₀_ne hmul
  have hc_pow : c_γ ^ extIndexInOne ep = 1 := by
    have hpow_sl : ∀ (n : ℕ) (τ : HilbertHalfSpace F),
        slash w0 (γ ^ n) pkg.f₀.1 τ = c_γ ^ n * pkg.f₀.1 τ := fun n ↦ by
      induction n with
      | zero => intro τ; simp [slash, automorphyFactor, detNormFactor]
      | succ n ih =>
        intro τ
        rw [pow_succ', slash_mul w0 hγ_pos (pow_mem hγ_pos n)]
        have h1 : slash w0 γ pkg.f₀.1 = fun τ' ↦ c_γ * pkg.f₀.1 τ' :=
          funext fun τ' ↦ (congrArg (fun g : HolomorphicHalfSpaceRing F ↦ g.1 τ') hf₀_sl).trans rfl
        rw [h1]
        calc automorphyFactor w0 (γ ^ n) τ * (c_γ * pkg.f₀.1 ((γ ^ n) • τ))
            = c_γ * slash w0 (γ ^ n) pkg.f₀.1 τ := by dsimp only [slash]; ring
          _ = c_γ * (c_γ ^ n * pkg.f₀.1 τ) := by rw [ih τ]
          _ = c_γ ^ (n + 1) * pkg.f₀.1 τ := by ring
    obtain ⟨τ₀, hτ₀⟩ := Function.ne_iff.mp (Subtype.coe_injective.ne pkg.hf₀_ne)
    have hmem_ext : γ ^ extIndexInOne ep ∈ extThetaLevelGroup ep :=
      pow_extIndexInOne_mem_extThetaLevelGroup ep (pkg.hΓ₀G hγ)
    have hinv_pow : slash w0 (γ ^ extIndexInOne ep) pkg.f₀.1 τ₀ = pkg.f₀.1 τ₀ :=
      congr_fun ((mem_classicalSubgroupForms_iff.mp pkg.hf₀_mem).1 _ hmem_ext) τ₀
    rw [hpow_sl (extIndexInOne ep) τ₀] at hinv_pow
    exact mul_right_cancel₀ hτ₀ (hinv_pow.trans (one_mul _).symm)
  exact ⟨c_γ, hc_pow,
    fun τ ↦ (congrArg (fun g : HolomorphicHalfSpaceRing F ↦ g.1 τ) hf₀_sl).trans rfl,
    fun k τ ↦ (congrArg (fun g : HolomorphicHalfSpaceRing F ↦ g.1 τ) (hfk_sl k)).trans rfl,
    fun a τ ↦ (congrArg (fun g : HolomorphicHalfSpaceRing F ↦ g.1 τ) (ha_sl a)).trans rfl⟩

end SlashCharacter

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
