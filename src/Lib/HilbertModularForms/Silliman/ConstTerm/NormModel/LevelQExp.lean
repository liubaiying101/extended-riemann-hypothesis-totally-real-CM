module

public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
public import Lib.HilbertModularForms.Geometry.Engine.RMLevelClosure
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMLevelLiftQSeries
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Lib.HilbertModularForms.Silliman.ConstTerm.RMLevelLiftQSeriesConv
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Explicit Global `q`-Expansion for `RMLevelClosure` and `M.Y c` (`LevelQExp`)

Constructs `RMLevelClosureQExpData` on `C.scheme.left` (with explicit convergent `q`-series
representation on the affine chart `W₀`) and pulls it back to `K(M.Y c)` and `K((M.X c).U_ab)`:
- `qExp_C_glob`, `qExp_Uab_glob`, `qExp_Y_glob`
- `ψ_Y_to_Uab`, `ψ_Uab_to_C`, `φO_Y_glob`, `φK_Y_glob`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section LevelClosureQExp

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma clear_denom_eval₂ {σ R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a : σ → S) (u uinv : S) (hu : u * uinv = 1) (P : MvPolynomial σ R) :
    u ^ P.totalDegree * MvPolynomial.eval₂ φ (fun i ↦ a i * uinv) P =
      ∑ s ∈ P.support, φ (P.coeff s) * u ^ (P.totalDegree - s.sum fun _ k ↦ k) *
        ∏ i ∈ s.support, a i ^ s i := by
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hpow : u ^ P.totalDegree = u ^ (P.totalDegree - s.sum fun _ k ↦ k) * ∏ i ∈ s.support, u ^ s i := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]; congr 1
    exact (Nat.sub_add_cancel (MvPolynomial.le_totalDegree hs)).symm
  change u ^ P.totalDegree * (φ (P.coeff s) * ∏ i ∈ s.support, (a i * uinv) ^ s i) = _
  rw [hpow, show u ^ (P.totalDegree - s.sum fun _ k ↦ k) * (∏ i ∈ s.support, u ^ s i) *
      (φ (P.coeff s) * ∏ i ∈ s.support, (a i * uinv) ^ s i) =
    φ (P.coeff s) * u ^ (P.totalDegree - s.sum fun _ k ↦ k) *
      ((∏ i ∈ s.support, u ^ s i) * ∏ i ∈ s.support, (a i * uinv) ^ s i) by ring]
  congr 1; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_pow, mul_left_comm, ← mul_pow, hu, one_pow, mul_one]

/-- Explicit `q`-expansion package for `C.scheme.left.functionField` with convergent `q`-series
representations on the affine Segre chart `W₀`. -/
structure RMLevelClosureQExpData
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] (ιO : O →+* ℂ)
    (C : RMLevelClosure P he hn hr hr1 i ιO) [AlgebraicGeometry.IsIntegral C.scheme.left] where
  W₀ : C.scheme.left.Opens
  hW₀ : IsAffineOpen W₀
  hneW₀ : Nonempty W₀
  φO : O →+* C.scheme.left.functionField
  hφO : Spec.map (CommRingCat.ofHom φO) =
    C.scheme.left.fromSpecStalk (genericPoint C.scheme.left) ≫ C.scheme.hom
  qExp : C.scheme.left.functionField →+*
    letI : IsDomain (FormalQSeries F (rmLevelLiftQLattice P he hn hr i) (FractionRing O)) :=
      isDomain_formalQSeries
    FractionRing (FormalQSeries F (rmLevelLiftQLattice P he hn hr i) (FractionRing O))
  hqExp_O : ∀ o : O,
    let M_lev := rmLevelLiftQLattice P he hn hr i
    letI : IsDomain (FormalQSeries F M_lev (FractionRing O)) := isDomain_formalQSeries
    qExp (φO o) =
      algebraMap (FormalQSeries F M_lev (FractionRing O)) _
        (FormalQSeries.constHom (algebraMap O (FractionRing O) o))
  eval_W₀ : ∀ b : Γ(C.scheme.left, W₀),
    let M_lev := rmLevelLiftQLattice P he hn hr i
    letI : IsDomain (FormalQSeries F M_lev (FractionRing O)) := isDomain_formalQSeries
    ∃ (N D : FormalQSeries F M_lev O) (fN fD : HilbertHalfSpace F → ℂ),
      D ≠ 0 ∧
      qExp (C.scheme.left.germToFunctionField W₀ b) =
        algebraMap (FormalQSeries F M_lev (FractionRing O)) _
          (TateCuspData.mapFormalQSeries (algebraMap O (FractionRing O)) N) /
        algebraMap (FormalQSeries F M_lev (FractionRing O)) _
          (TateCuspData.mapFormalQSeries (algebraMap O (FractionRing O)) D) ∧
      IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO N) fN ∧
      IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO D) fD ∧
      AnalyticOnNhd ℂ (fun z ↦ fN (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) ∧
      AnalyticOnNhd ℂ (fun z ↦ fD (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) ∧
      ∀ τ : HilbertHalfSpace F, New.LandsIn (C.point τ).left W₀ →
        fD τ ≠ 0 ∧ fN τ = fD τ * New.PointFn.ofSection b (.of ℂ) (C.point τ).left
  hW₀_nhd : ∀ τ₀ : HilbertHalfSpace F, New.LandsIn (C.point τ₀).left W₀ →
    ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
      New.LandsIn (C.point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left W₀

/-- Existence of `RMLevelClosureQExpData` from a lifted root of unity `ζ : Oˣ`. -/
theorem exists_rmLevelClosureQExpData
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex' P e n r i)
    (C : RMLevelClosure P he hn hr hr1 i ιO) [AlgebraicGeometry.IsIntegral C.scheme.left] :
    Nonempty (RMLevelClosureQExpData ιO C) := by
  classical
  let Ω := RMLevelIndex P e (r ^ i * (r * r * n))
  let T := RMLevelIndex P e (r * r * n)
  let M_lev := rmLevelLiftQLattice P he hn hr i
  let K := FractionRing O
  let : IsDomain (FormalQSeries F M_lev K) := isDomain_formalQSeries
  let Q := FormalQSeries F M_lev K
  let FQ := FractionRing Q
  let τI : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
  let s₀ : Ω → T := fun ω ↦
    (exists_rmLevelThetaCoord_apply_ne_zero P he hn hr τI hr1
      (rmLevelLift P e (r ^ i * (r * r * n)) τI ω)).choose
  have hs₀_ne (ω : Ω) :
      rmLevelThetaCoord P e n r τI (s₀ ω) (rmLevelLift P e (r ^ i * (r * r * n)) τI ω) ≠ 0 :=
    (exists_rmLevelThetaCoord_apply_ne_zero P he hn hr τI hr1
      (rmLevelLift P e (r ^ i * (r * r * n)) τI ω)).choose_spec
  let numO (g : Ω → T) : FormalQSeries F M_lev O :=
    ∏ ω : Ω, rmLevelLiftQSeries P he hn hr i ω (g ω) ζ
  let denomO : FormalQSeries F M_lev O := numO s₀
  let numK (g : Ω → T) : Q := TateCuspData.mapFormalQSeries (algebraMap O K) (numO g)
  let denomK : Q := numK s₀
  let A_ℂ (g : Ω → T) (τ : HilbertHalfSpace F) : ℂ :=
    ∏ ω : Ω, rmLevelScaleFactor P e n r i ω τ *
      rmLevelThetaCoord P e n r τ (g ω) (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)
  have hζ_u : Units.map ιO.toMonoidHom ζ = zetaLevelComplex' P e n r i := Units.ext hζ
  have hnum_conv (g : Ω → T) :
      IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO (numO g)) (A_ℂ g) := by
    have hmap : TateCuspData.mapFormalQSeries ιO (numO g) =
        ∏ ω : Ω, rmLevelLiftQSeries P he hn hr i ω (g ω) (zetaLevelComplex' P e n r i) := by
      simp only [numO, map_prod]
      exact Finset.prod_congr rfl fun ω _ ↦ by rw [rmLevelLiftQSeries_map, hζ_u]
    rw [hmap]
    exact isConvergentQSeries_prod Finset.univ fun ω _ ↦
      isConvergentQSeries_rmLevelLiftQSeries P he hn hr i ω (g ω)
  have hA_τI_ne : A_ℂ s₀ τI ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ω _ ↦ mul_ne_zero (rmLevelScaleFactor_ne_zero P e n r i ω τI) (hs₀_ne ω)
  have hdenomO_ne : denomO ≠ 0 := fun h0 ↦ by
    have hs1 : HasSum (fun ν : PosSupport M_lev ↦ (0 : FormalQSeries F M_lev ℂ).coeff ν * eF ν.1 τI)
        (A_ℂ s₀ τI) := by simpa [denomO, h0] using (hnum_conv s₀ τI).2
    have hs0 : HasSum (fun ν : PosSupport M_lev ↦ (0 : FormalQSeries F M_lev ℂ).coeff ν * eF ν.1 τI) 0 := by
      have : (fun ν : PosSupport M_lev ↦ (0 : FormalQSeries F M_lev ℂ).coeff ν * eF ν.1 τI) = 0 :=
        funext fun _ ↦ zero_mul _
      rw [this]; exact hasSum_zero
    exact hA_τI_ne (hs1.unique hs0)
  have hdenomK_ne : denomK ≠ 0 := fun h0 ↦ hdenomO_ne <| FormalQSeries.ext (funext fun ν ↦
    IsFractionRing.injective O K ((congrArg (fun f : Q ↦ f.coeff ν) h0).trans (map_zero _).symm))
  have hdenomFQ_ne : algebraMap Q FQ denomK ≠ 0 :=
    fun h ↦ hdenomK_ne (IsFractionRing.injective Q FQ (h.trans (map_zero _).symm))
  let denomInv : FQ := (algebraMap Q FQ denomK)⁻¹
  have hdenom_mul : algebraMap Q FQ denomK * denomInv = 1 := mul_inv_cancel₀ hdenomFQ_ne
  let constFQ : O →+* FQ := (algebraMap Q FQ).comp (FormalQSeries.constHom.comp (algebraMap O K))
  let ratioFQ (g : Ω → T) : FQ := algebraMap Q FQ (numK g) * denomInv
  let L_pi := New.LineBundle.pi (levelCoordBundle C)
  let W₀ := L_pi.opens s₀
  obtain ⟨hW₀, π₀, hπ₀_surj, hπ₀_base, hπ₀_eval⟩ :=
    (isProjEmbedding_pi_rmLevelCoordBundle P he hn hr hr1 i ιO C).exists_affine_chart s₀
  have hconst_map {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] (ψ : R₁ →+* R₂) (a : R₁) :
      TateCuspData.mapFormalQSeries (M := M_lev) ψ (FormalQSeries.constHom a) =
        FormalQSeries.constHom (ψ a) := by
    ext ν; change ψ (if ν = PosSupport.zero _ then a else 0) = if ν = PosSupport.zero _ then ψ a else 0
    split_ifs <;> simp
  let Q_hom (P_poly : MvPolynomial (Ω → T) O) : FormalQSeries F M_lev O :=
    ∑ s ∈ P_poly.support, FormalQSeries.constHom (P_poly.coeff s) *
      denomO ^ (P_poly.totalDegree - s.sum fun _ k ↦ k) * ∏ g ∈ s.support, numO g ^ s g
  let fN (P_poly : MvPolynomial (Ω → T) O) (τ : HilbertHalfSpace F) : ℂ :=
    ∑ s ∈ P_poly.support, ιO (P_poly.coeff s) *
      A_ℂ s₀ τ ^ (P_poly.totalDegree - s.sum fun _ k ↦ k) * ∏ g ∈ s.support, A_ℂ g τ ^ s g
  have hQ_eval_eq (P_poly : MvPolynomial (Ω → T) O) :
      MvPolynomial.eval₂ constFQ ratioFQ P_poly =
        algebraMap Q FQ (TateCuspData.mapFormalQSeries (algebraMap O K) (Q_hom P_poly)) /
        algebraMap Q FQ (TateCuspData.mapFormalQSeries (algebraMap O K) (denomO ^ P_poly.totalDegree)) := by
    have hmul : (algebraMap Q FQ denomK) ^ P_poly.totalDegree * MvPolynomial.eval₂ constFQ ratioFQ P_poly =
        algebraMap Q FQ (TateCuspData.mapFormalQSeries (algebraMap O K) (Q_hom P_poly)) := by
      rw [clear_denom_eval₂ constFQ (fun g ↦ algebraMap Q FQ (numK g))
        (algebraMap Q FQ denomK) denomInv hdenom_mul P_poly]
      simp only [Q_hom, map_sum, map_mul, map_pow, map_prod, numK, denomK, denomO, constFQ, RingHom.comp_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [hconst_map]
    rw [map_pow, map_pow]
    exact eq_div_of_mul_eq (pow_ne_zero _ hdenomFQ_ne) (by rw [mul_comm]; exact hmul)
  have hQ_hom_iff (P_poly : MvPolynomial (Ω → T) O) :
      MvPolynomial.eval₂ constFQ ratioFQ P_poly = 0 ↔ Q_hom P_poly = 0 := by
    rw [hQ_eval_eq P_poly, div_eq_zero_iff]
    constructor
    · rintro (h0 | h0)
      · have hK0 := IsFractionRing.injective Q FQ (h0.trans (map_zero _).symm)
        exact FormalQSeries.ext (funext fun ν ↦ IsFractionRing.injective O K
          ((congrArg (fun f : Q ↦ f.coeff ν) hK0).trans (map_zero _).symm))
      · exfalso; rw [map_pow, map_pow] at h0; exact pow_ne_zero _ hdenomFQ_ne h0
    · intro h0; left; rw [h0, map_zero, map_zero]
  have hQ_conv (P_poly : MvPolynomial (Ω → T) O) :
      IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO (Q_hom P_poly)) (fN P_poly) := by
    have hmap : TateCuspData.mapFormalQSeries ιO (Q_hom P_poly) =
        ∑ s ∈ P_poly.support, FormalQSeries.constHom (ιO (P_poly.coeff s)) *
          (TateCuspData.mapFormalQSeries ιO denomO) ^ (P_poly.totalDegree - s.sum fun _ k ↦ k) *
          ∏ g ∈ s.support, (TateCuspData.mapFormalQSeries ιO (numO g)) ^ s g := by
      simp [Q_hom, map_sum, map_mul, map_pow, map_prod, hconst_map]
    rw [hmap]
    exact isConvergentQSeries_sum P_poly.support fun s _ ↦ hasSum_formalQSeries_mul
      (hasSum_formalQSeries_mul (isConvergentQSeries_constHom (ιO (P_poly.coeff s))) ((hnum_conv s₀).pow _))
      (isConvergentQSeries_prod s.support fun g _ ↦ (hnum_conv g).pow _)
  have hAn (g : Ω → T) (τ₀ : InfinitePlace F → ℂ) (hτ₀ : τ₀ ∈ halfSpaceSet F) :
      AnalyticAt ℂ (fun z ↦ A_ℂ g (fun w ↦ UpperHalfPlane.ofComplex (z w))) τ₀ :=
    (Finset.analyticAt_prod Finset.univ fun ω _ ↦
      rmLevelScaleFactor_mul_analyticAt_tau P he hn.pos.ne' i ω (g ω) hτ₀).congr
      (Filter.Eventually.of_forall fun τ ↦ by simp only [A_ℂ, Finset.prod_apply]; rfl)
  have hfN_an (P_poly : MvPolynomial (Ω → T) O) :
      AnalyticOnNhd ℂ (fun z ↦ fN P_poly (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) :=
    fun τ₀ hτ₀ ↦ (Finset.analyticAt_sum P_poly.support fun s _ ↦
      ((analyticAt_const (v := ιO (P_poly.coeff s))).mul
          ((hAn s₀ τ₀ hτ₀).pow (P_poly.totalDegree - s.sum fun _ k ↦ k))).mul
        (Finset.analyticAt_prod s.support fun g _ ↦ (hAn g τ₀ hτ₀).pow (s g))).congr
      (Filter.Eventually.of_forall fun τ ↦ by simp [fN, Finset.sum_apply, Finset.prod_apply])
  have hcoords (τ : HilbertHalfSpace F) :
      L_pi.IsHomogeneousCoords (C.point τ).left
        (fun g ↦ ∏ ω : Ω, rmLevelThetaCoord P e n r τ (g ω) (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)) :=
    New.LineBundle.IsHomogeneousCoords.pi fun ω ↦ isHomogeneousCoords_rmLevelClosure_point P he hn hr hr1 i ιO C τ ω
  have hscale_ne (τ : HilbertHalfSpace F) : (∏ ω : Ω, rmLevelScaleFactor P e n r i ω τ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ω _ ↦ rmLevelScaleFactor_ne_zero P e n r i ω τ
  have hA_eq_scale (g : Ω → T) (τ : HilbertHalfSpace F) :
      A_ℂ g τ = (∏ ω : Ω, rmLevelScaleFactor P e n r i ω τ) *
        (∏ ω : Ω, rmLevelThetaCoord P e n r τ (g ω) (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)) := by
    simp only [A_ℂ, Finset.prod_mul_distrib]
  have hratio_eq (τ : HilbertHalfSpace F) (hlands : New.LandsIn (C.point τ).left W₀) (g : Ω → T) :
      L_pi.transition s₀ g (.of ℂ) (C.point τ).left = A_ℂ g τ * (A_ℂ s₀ τ)⁻¹ := by
    have hu : IsUnit (∏ ω : Ω, rmLevelThetaCoord P e n r τ (s₀ ω) (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)) :=
      ((hcoords τ).landsIn_iff_isUnit s₀).mp hlands
    rw [show L_pi.transition s₀ g (.of ℂ) (C.point τ).left =
      (∏ ω : Ω, rmLevelThetaCoord P e n r τ (g ω) (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)) *
        (∏ ω : Ω, rmLevelThetaCoord P e n r τ (s₀ ω) (rmLevelLift P e (r ^ i * (r * r * n)) τ ω))⁻¹ from by
      simpa only [Ring.inverse_eq_inv'] using (hcoords τ).transition_eq_mul_inverse hu g]
    rw [hA_eq_scale g τ, hA_eq_scale s₀ τ, mul_inv]
    have hsc := hscale_ne τ; field_simp [hsc]
  have hA_s0_ne (τ : HilbertHalfSpace F) (hlands : New.LandsIn (C.point τ).left W₀) : A_ℂ s₀ τ ≠ 0 := by
    rw [hA_eq_scale]; exact mul_ne_zero (hscale_ne τ) (((hcoords τ).landsIn_iff_isUnit s₀).mp hlands).ne_zero
  have hfN_eval (P_poly : MvPolynomial (Ω → T) O) (τ : HilbertHalfSpace F)
      (hlands : New.LandsIn (C.point τ).left W₀) :
      fN P_poly τ = A_ℂ s₀ τ ^ P_poly.totalDegree * New.PointFn.ofSection (π₀ P_poly) (.of ℂ) (C.point τ).left := by
    have hev := hπ₀_eval hlands P_poly
    have hbase : CommRingCat.Hom.hom (Spec.preimage ((C.point τ).left ≫ C.scheme.hom)) = ιO := by
      rw [Over.w (C.point τ)]
      change CommRingCat.Hom.hom (Spec.preimage (Spec.map (CommRingCat.ofHom ιO))) = ιO
      rw [Spec.preimage_map]; rfl
    rw [hbase] at hev
    have htr : (fun g ↦ L_pi.transition s₀ g (.of ℂ) (C.point τ).left) = fun g ↦ A_ℂ g τ * (A_ℂ s₀ τ)⁻¹ :=
      funext fun g ↦ hratio_eq τ hlands g
    rw [hev, htr]
    exact (clear_denom_eval₂ ιO (fun g ↦ A_ℂ g τ) _ _ (mul_inv_cancel₀ (hA_s0_ne τ hlands)) P_poly).symm
  have hker (P_poly : MvPolynomial (Ω → T) (CommRingCat.of O)) (hP : P_poly ∈ RingHom.ker π₀) :
      MvPolynomial.eval₂ constFQ ratioFQ P_poly = 0 := by
    rw [hQ_hom_iff]
    let τI_c : InfinitePlace F → ℂ := fun _ ↦ Complex.I
    have hτI_mem : τI_c ∈ halfSpaceSet F := fun _ ↦ by simp [τI_c]
    have hτI_ne : A_ℂ s₀ (fun w ↦ UpperHalfPlane.ofComplex (τI_c w)) ≠ 0 := by
      have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τI_c w)) = τI := funext fun w ↦
        UpperHalfPlane.ext (by
          dsimp only [τI_c, τI]
          exact congrArg UpperHalfPlane.coe
            (UpperHalfPlane.ofComplex_apply_of_im_pos (by simp : 0 < Complex.I.im)))
      rw [hτ_eq]; exact hA_τI_ne
    have hG_ev : ∀ᶠ z in 𝓝 τI_c, fN P_poly (fun w ↦ UpperHalfPlane.ofComplex (z w)) = 0 := by
      filter_upwards [isOpen_halfSpaceSet.mem_nhds hτI_mem,
        (hAn s₀ τI_c hτI_mem).continuousAt.eventually_ne hτI_ne] with z _ hz0
      let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
      have hθ_ne : (∏ ω : Ω, rmLevelThetaCoord P e n r τ' (s₀ ω)
          (rmLevelLift P e (r ^ i * (r * r * n)) τ' ω)) ≠ 0 := fun h ↦
        hz0 (by change A_ℂ s₀ τ' = 0; rw [hA_eq_scale, h, mul_zero])
      have hlands : New.LandsIn (C.point τ').left W₀ := ((hcoords τ').landsIn_iff_isUnit s₀).mpr hθ_ne.isUnit
      rw [hfN_eval P_poly τ' hlands, RingHom.mem_ker.mp hP, ← map_zero π₀, hπ₀_eval hlands 0, map_zero, mul_zero]
    have hG_zero := (hfN_an P_poly).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isConnected_halfSpaceSet.isPreconnected hτI_mem hG_ev
    have hQ_conv0 : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO (Q_hom P_poly)) 0 := by
      have hfn0 : fN P_poly = 0 := funext fun τ ↦ by
        have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
          funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
        simpa only [hτ_eq, Pi.zero_apply] using hG_zero (fun w ↦ (τ w).im_pos)
      have h1 := hQ_conv P_poly
      rwa [hfn0] at h1
    exact FormalQSeries.ext (funext fun ν ↦ hιO
      ((congrArg (fun f : FormalQSeries F M_lev ℂ ↦ f.coeff ν)
        (formalQSeries_eq_zero_of_isConvergentQSeries_zero hQ_conv0)).trans (map_zero ιO).symm))
  let chartHom : Γ(C.scheme.left, W₀) →+* FQ :=
    RingHom.liftOfRightInverse π₀ (Function.surjInv hπ₀_surj) (Function.rightInverse_surjInv hπ₀_surj)
      ⟨MvPolynomial.eval₂Hom constFQ ratioFQ, hker⟩
  have hchart_apply (P_poly : MvPolynomial (Ω → T) (CommRingCat.of O)) :
      chartHom (π₀ P_poly) = MvPolynomial.eval₂ constFQ ratioFQ P_poly :=
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ P_poly
  have hchart_inj : Function.Injective chartHom := by
    rw [injective_iff_map_eq_zero]; intro b hb
    obtain ⟨P_poly, rfl⟩ := hπ₀_surj b
    rw [hchart_apply, hQ_hom_iff] at hb
    have hF0 (τ : HilbertHalfSpace F) : fN P_poly τ = 0 := by
      have hs1 : HasSum (fun ν : PosSupport M_lev ↦ (0 : FormalQSeries F M_lev ℂ).coeff ν * eF ν.1 τ) (fN P_poly τ) := by
        have h1 := (hQ_conv P_poly τ).2
        rwa [hb, map_zero] at h1
      have hs0 : HasSum (fun ν : PosSupport M_lev ↦ (0 : FormalQSeries F M_lev ℂ).coeff ν * eF ν.1 τ) 0 := by
        have : (fun ν : PosSupport M_lev ↦ (0 : FormalQSeries F M_lev ℂ).coeff ν * eF ν.1 τ) = 0 := funext fun _ ↦ zero_mul _
        rw [this]; exact hasSum_zero
      exact hs1.unique hs0
    have hagree (τ : HilbertHalfSpace F) (hlands : New.LandsIn (C.point τ).left W₀) :
        New.PointFn.ofSection (π₀ P_poly) (.of ℂ) (C.point τ).left =
          New.PointFn.ofSection (0 : Γ(C.scheme.left, W₀)) (.of ℂ) (C.point τ).left := by
      rw [← map_zero π₀, hπ₀_eval hlands 0, map_zero]
      exact (mul_eq_zero.mp ((hfN_eval P_poly τ hlands).symm.trans (hF0 τ))).resolve_left
        (pow_ne_zero _ (hA_s0_ne τ hlands))
    have h_ext := C.isSeparatingFamily.pointFn_ext
      (New.PointFn.isRegularOn_ofSection (π₀ P_poly))
      (New.PointFn.isRegularOn_ofSection (0 : Γ(C.scheme.left, W₀)))
      hagree Γ(C.scheme.left, W₀) hW₀.fromSpec (New.landsIn_fromSpec hW₀ (𝟙 _))
    rwa [← Category.id_comp hW₀.fromSpec, ← Spec.map_id,
      New.PointFn.ofSection_map_fromSpec, New.PointFn.ofSection_map_fromSpec] at h_ext
  have hlands_τI : New.LandsIn (C.point τI).left W₀ :=
    ((hcoords τI).landsIn_iff_isUnit s₀).mpr (Finset.prod_ne_zero_iff.mpr fun ω _ ↦ hs₀_ne ω).isUnit
  have hneW₀ : Nonempty W₀ := ⟨⟨(C.point τI).left (IsLocalRing.closedPoint ℂ), hlands_τI trivial⟩⟩
  have hfrac : IsFractionRing Γ(C.scheme.left, W₀) C.scheme.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen C.scheme.left W₀ hW₀
  let qExp : C.scheme.left.functionField →+* FQ := IsFractionRing.lift hchart_inj
  let φO : O →+* C.scheme.left.functionField :=
    (C.scheme.left.germToFunctionField W₀).hom.comp (π₀.comp MvPolynomial.C)
  have hφO_spec : Spec.map (CommRingCat.ofHom φO) =
      C.scheme.left.fromSpecStalk (genericPoint C.scheme.left) ≫ C.scheme.hom := by
    have hmem : genericPoint C.scheme.left ∈ W₀ :=
      ((genericPoint_spec C.scheme.left).mem_open_set_iff W₀.isOpen).mpr
        (by rw [Set.univ_inter]; exact Set.nonempty_coe_sort.mp hneW₀)
    change Spec.map (CommRingCat.ofHom (π₀.comp MvPolynomial.C) ≫ C.scheme.left.germToFunctionField W₀) = _
    rw [Spec.map_comp, show Spec.map (CommRingCat.ofHom (π₀.comp MvPolynomial.C)) =
      hW₀.fromSpec ≫ C.scheme.hom from hπ₀_base, ← Category.assoc]
    exact congrArg (· ≫ C.scheme.hom) (hW₀.fromSpecStalk_eq_fromSpecStalk hmem)
  have hqExp_O : ∀ o : O, qExp (φO o) =
      algebraMap (FormalQSeries F M_lev (FractionRing O)) _
        (FormalQSeries.constHom (algebraMap O (FractionRing O) o)) := fun o ↦ by
    change qExp (algebraMap Γ(C.scheme.left, W₀) C.scheme.left.functionField (π₀ (MvPolynomial.C o))) = _
    rw [IsFractionRing.lift_algebraMap, hchart_apply, MvPolynomial.eval₂_C]; rfl
  have heval_W₀ : ∀ b : Γ(C.scheme.left, W₀),
      ∃ (N D : FormalQSeries F M_lev O) (fN' fD' : HilbertHalfSpace F → ℂ),
        D ≠ 0 ∧
        qExp (C.scheme.left.germToFunctionField W₀ b) =
          algebraMap (FormalQSeries F M_lev (FractionRing O)) _
            (TateCuspData.mapFormalQSeries (algebraMap O (FractionRing O)) N) /
          algebraMap (FormalQSeries F M_lev (FractionRing O)) _
            (TateCuspData.mapFormalQSeries (algebraMap O (FractionRing O)) D) ∧
        IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO N) fN' ∧
        IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO D) fD' ∧
        AnalyticOnNhd ℂ (fun z ↦ fN' (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) ∧
        AnalyticOnNhd ℂ (fun z ↦ fD' (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) ∧
        ∀ τ : HilbertHalfSpace F, New.LandsIn (C.point τ).left W₀ →
          fD' τ ≠ 0 ∧ fN' τ = fD' τ * New.PointFn.ofSection b (.of ℂ) (C.point τ).left := fun b ↦ by
    obtain ⟨P_poly, rfl⟩ := hπ₀_surj b
    have hq_eq : qExp (C.scheme.left.germToFunctionField W₀ (π₀ P_poly)) =
        algebraMap (FormalQSeries F M_lev (FractionRing O)) _
          (TateCuspData.mapFormalQSeries (algebraMap O (FractionRing O)) (Q_hom P_poly)) /
        algebraMap (FormalQSeries F M_lev (FractionRing O)) _
          (TateCuspData.mapFormalQSeries (algebraMap O (FractionRing O)) (denomO ^ P_poly.totalDegree)) := by
      change qExp (algebraMap Γ(C.scheme.left, W₀) C.scheme.left.functionField (π₀ P_poly)) = _
      rw [IsFractionRing.lift_algebraMap, hchart_apply]; exact hQ_eval_eq P_poly
    have hconv_D : IsConvergentQSeries
        (TateCuspData.mapFormalQSeries ιO (denomO ^ P_poly.totalDegree))
        (fun τ ↦ A_ℂ s₀ τ ^ P_poly.totalDegree) := by
      rw [map_pow]; exact (hnum_conv s₀).pow P_poly.totalDegree
    have han_D : AnalyticOnNhd ℂ
        (fun z ↦ A_ℂ s₀ (fun w ↦ UpperHalfPlane.ofComplex (z w)) ^ P_poly.totalDegree)
        (halfSpaceSet F) := fun τ₀ hτ₀ ↦ (hAn s₀ τ₀ hτ₀).pow P_poly.totalDegree
    have : IsDomain (FormalQSeries F M_lev O) := isDomain_formalQSeries
    exact ⟨Q_hom P_poly, denomO ^ P_poly.totalDegree, fN P_poly, fun τ ↦ A_ℂ s₀ τ ^ P_poly.totalDegree,
      pow_ne_zero _ hdenomO_ne, hq_eq, hQ_conv P_poly, hconv_D, hfN_an P_poly, han_D,
      fun τ hlands ↦ ⟨pow_ne_zero _ (hA_s0_ne τ hlands), hfN_eval P_poly τ hlands⟩⟩
  have hW₀_nhd : ∀ τ₀ : HilbertHalfSpace F, New.LandsIn (C.point τ₀).left W₀ →
      ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
        New.LandsIn (C.point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left W₀ := fun τ₀ hτ₀ ↦ by
    have hτ₀_c : (fun w ↦ (τ₀ w : ℂ)) ∈ halfSpaceSet F := fun w ↦ (τ₀ w).im_pos
    have hτ₀_ne : A_ℂ s₀ (fun w ↦ UpperHalfPlane.ofComplex (τ₀ w : ℂ)) ≠ 0 := by
      simpa only [show (fun w ↦ UpperHalfPlane.ofComplex (τ₀ w : ℂ)) = τ₀ from
        funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ w).im_pos] using hA_s0_ne τ₀ hτ₀
    filter_upwards [(hAn s₀ _ hτ₀_c).continuousAt.eventually_ne hτ₀_ne] with z hz0
    exact ((hcoords _).landsIn_iff_isUnit s₀).mpr
      (Ne.isUnit fun h ↦ hz0 (by rw [hA_eq_scale, h, mul_zero]))
  exact ⟨⟨W₀, hW₀, hneW₀, φO, hφO_spec, qExp, hqExp_O, heval_W₀, hW₀_nhd⟩⟩

/-- Construct `RMLevelClosureQExpData` from a lifted root of unity `ζ : Oˣ`. -/
def mkRMLevelClosureQExpData {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex' P e n r i)
    (C : RMLevelClosure P he hn hr hr1 i ιO) [AlgebraicGeometry.IsIntegral C.scheme.left] :
    RMLevelClosureQExpData ιO C := Classical.choice (exists_rmLevelClosureQExpData hιO ζ hζ C)

end LevelClosureQExp

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
