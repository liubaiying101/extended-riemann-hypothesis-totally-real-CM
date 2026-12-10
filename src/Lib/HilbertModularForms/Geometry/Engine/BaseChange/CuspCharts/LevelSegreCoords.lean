module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelSegreSetup
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaUnitInvar
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaQSeriesConv
import Mathlib.Tactic.Ext
import Mathlib.Tactic.SplitIfs

/-!
# Segre Coordinate `q`-Series and Convergence Helpers (`M2b`)

Defines `segreNum` and `segreFval` for the Segre projective embedding of `C_aug ⊆ C × C0` and
proves convergence (`isConvergentQSeries_segreNum`, `isConvergentQSeries_polyHom`) and homogeneous
coordinate compatibility (`isHomogeneousCoords_segreFval`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open New New.LineBundle
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section LevelSegreCoords

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Segre numerator `q`-series `num α ∈ RMLevelTorsionQ0Ring P he hn hr i O`. -/
def segreNum {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ζ₁ ζ_T : Oˣ}
    (hζ₁_pow : ζ₁ ^ Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) = 1)
    (hζT_pow : ζ_T ^ Nat.card (RMLevelIndex P e (r * r * n)) = 1)
    (α : (b : Bool) → RMAugLevelSegreIdx P e n r i b) :
    RMLevelTorsionQ0Ring P he hn hr i O :=
  (∏ ω : RMLevelIndex P e (r ^ i * (r * r * n)),
    (⟨rmLevelTorsionQSeries P he hn hr i ω (α false ω) ζ₁,
      rmLevelTorsionQSeries_mem_formalRingQ0 P he hn hr i ω (α false ω) hζ₁_pow⟩ :
      RMLevelTorsionQ0Ring P he hn hr i O)) *
    rmAugToTorsionQ0 P he hn hr i O
      ⟨rmAugNullNumQSeries P he hn hr (α true) ζ_T,
        rmAugNullNumQSeries_mem_formalRingQ0 he hn hr hζT_pow (α true)⟩

/-- Complex Segre coordinate value `Fval α τ ∈ ℂ`. -/
def segreFval (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ)
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    (α : (b : Bool) → RMAugLevelSegreIdx P e n r i b) (τ : HilbertHalfSpace F) : ℂ :=
  (∏ ω : RMLevelIndex P e (r ^ i * (r * r * n)),
    rmLevelTorsionThetaCoord P e n r i τ ω (α false ω)) *
    rmAugNullCoords P e n r τ (α true)

theorem isConvergentQSeries_segreNum {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {ζ₁ ζ_T : Oˣ}
    (hζ₁ : ιO ζ₁ = zetaLevelTorsionComplex P e n r i)
    (hζ_T : ιO ζ_T = zetaLevelComplex P e n r)
    (hζ₁_pow : ζ₁ ^ Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) = 1)
    (hζT_pow : ζ_T ^ Nat.card (RMLevelIndex P e (r * r * n)) = 1)
    (α : (b : Bool) → RMAugLevelSegreIdx P e n r i b) :
    IsConvergentQSeries
      (TateCuspData.mapFormalQSeries ιO (segreNum he hn hr i hζ₁_pow hζT_pow α).1)
      (segreFval P e n r i α) := by
  have hζ₁_u : Units.map ιO.toMonoidHom ζ₁ = zetaLevelTorsionComplex P e n r i := Units.ext hζ₁
  have hζT_u : Units.map ιO.toMonoidHom ζ_T = zetaLevelComplex P e n r := Units.ext hζ_T
  have h1 : IsConvergentQSeries
      (TateCuspData.mapFormalQSeries ιO
        (∏ ω : RMLevelIndex P e (r ^ i * (r * r * n)),
          rmLevelTorsionQSeries P he hn hr i ω (α false ω) ζ₁))
      (fun τ ↦ ∏ ω : RMLevelIndex P e (r ^ i * (r * r * n)),
        rmLevelTorsionThetaCoord P e n r i τ ω (α false ω)) := by
    rw [map_prod]
    refine isConvergentQSeries_prod Finset.univ fun ω _ ↦ ?_
    rw [rmLevelTorsionQSeries_map, hζ₁_u]
    exact isConvergentQSeries_rmLevelTorsionQSeries P he hn hr i ω (α false ω)
  have h2 : IsConvergentQSeries
      (TateCuspData.mapFormalQSeries ιO
        (rmAugToTorsionQ0 P he hn hr i O
          ⟨rmAugNullNumQSeries P he hn hr (α true) ζ_T,
            rmAugNullNumQSeries_mem_formalRingQ0 he hn hr hζT_pow (α true)⟩).1)
      (fun τ ↦ rmAugNullCoords P e n r τ (α true)) := by
    have hmap_le : TateCuspData.mapFormalQSeries ιO
        (rmAugToTorsionQ0 P he hn hr i O
          ⟨rmAugNullNumQSeries P he hn hr (α true) ζ_T,
            rmAugNullNumQSeries_mem_formalRingQ0 he hn hr hζT_pow (α true)⟩).1 =
        formalQSeriesOfLe (rmAugQLattice_le_rmLevelTorsionQLattice P he hn hr i) ℂ
          (TateCuspData.mapFormalQSeries ιO (rmAugNullNumQSeries P he hn hr (α true) ζ_T)) := by
      ext ν; change ιO (if h : _ then _ else 0) = if h : _ then ιO _ else 0
      split_ifs <;> simp
    rw [hmap_le]
    refine isConvergentQSeries_formalQSeriesOfLe _ ?_
    cases hα : α true with
    | inl s =>
      rw [rmAugNullNumQSeries.eq_def, map_pow, rmThetaQLatticeToAug_map,
        rmLevelThetaNullQSeries_map, hζT_u]
      exact (isConvergentQSeries_rmLevelThetaNull_aug P he hn hr s).pow _
    | inr u =>
      cases u; rw [rmAugNullNumQSeries.eq_def, rmAugE0QSeries_map]
      exact isConvergentQSeries_rmAugNullNum P he hn hr (Sum.inr ())
  have hmul : (segreNum he hn hr i hζ₁_pow hζT_pow α).1 =
      (∏ ω : RMLevelIndex P e (r ^ i * (r * r * n)),
        rmLevelTorsionQSeries P he hn hr i ω (α false ω) ζ₁) *
      (rmAugToTorsionQ0 P he hn hr i O
        ⟨rmAugNullNumQSeries P he hn hr (α true) ζ_T,
          rmAugNullNumQSeries_mem_formalRingQ0 he hn hr hζT_pow (α true)⟩).1 := by
    change (FormalRingQ0 _ _ _ O).subtype (segreNum he hn hr i hζ₁_pow hζT_pow α) = _
    dsimp only [segreNum]; rw [map_mul, map_prod]; rfl
  rw [hmul, map_mul]
  exact hasSum_formalQSeries_mul h1 h2

theorem isHomogeneousCoords_segreFval {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) {hr1 : 1 < r} (i : ℕ)
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (C_aug : RMAugLevelClosure C C0) (τ : HilbertHalfSpace F) :
    (rmAugLevelSegreBundle C_aug).IsHomogeneousCoords (C_aug.point τ).left
      (fun α ↦ segreFval P e n r i α τ) := by
  let v : (b : Bool) → RMAugLevelSegreIdx P e n r i b → ℂ
    | false => fun k ↦ ∏ ω, rmLevelTorsionThetaCoord P e n r i τ ω (k ω)
    | true => rmAugNullCoords P e n r τ
  have hv : ∀ b : Bool,
      ((rmAugLevelSegreTargetBundle C C0 b).pull (C_aug.proj b).left).IsHomogeneousCoords
        (C_aug.point τ).left (v b)
    | false => by
        rw [IsHomogeneousCoords.pull_iff, ← Over.comp_left, C_aug.point_comp_proj τ false]
        exact IsHomogeneousCoords.pi fun ω ↦
          (isHomogeneousCoords_rmLevelClosure_point P he hn hr hr1 i ιO C τ ω).smul
            (rmLevelTorsionScale_ne_zero P e n r i τ ω).isUnit
    | true => by
        rw [IsHomogeneousCoords.pull_iff, ← Over.comp_left, C_aug.point_comp_proj τ true]
        change (rmAugC0Bundle C0).IsHomogeneousCoords (C0.point τ).left (rmAugNullCoords P e n r τ)
        dsimp only [rmAugC0Bundle]
        rw [IsHomogeneousCoords.pull_iff, ← Over.comp_left, C0.point_comp_proj]
        exact rmAugNullCoordPoint_isHomogeneousCoords P he hn hr hr1 ιO τ
  have hpi := IsHomogeneousCoords.pi hv
  have heq : (fun α : (b : Bool) → RMAugLevelSegreIdx P e n r i b ↦ ∏ b : Bool, v b (α b)) =
      fun α ↦ segreFval P e n r i α τ := funext fun α ↦ by
    rw [Fintype.prod_bool, mul_comm]; rfl
  rw [heq] at hpi
  exact hpi

theorem isConvergentQSeries_polyHom {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {U : Subgroup (𝓞 F)ˣ}
    {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {O σ : Type} [CommRing O] {ιO : O →+* ℂ}
    {num : σ → FormalRingQ0 M U hU O} {Fval : σ → HilbertHalfSpace F → ℂ}
    (hnum : ∀ α, IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO (num α).1) (Fval α))
    (b₀ : σ) (P_pol : MvPolynomial σ O) :
    IsConvergentQSeries
      (TateCuspData.mapFormalQSeries ιO
        (∑ s ∈ P_pol.support, formalRingQ0ConstRingHom M U hU O (P_pol.coeff s) *
          (num b₀) ^ (P_pol.totalDegree - s.sum fun _ k ↦ k) *
          ∏ α ∈ s.support, num α ^ s α).1)
      (fun τ ↦ ∑ s ∈ P_pol.support, ιO (P_pol.coeff s) *
        (Fval b₀ τ) ^ (P_pol.totalDegree - s.sum fun _ k ↦ k) *
        ∏ α ∈ s.support, (Fval α τ) ^ s α) := by
  have hconst_map (a : O) :
      TateCuspData.mapFormalQSeries (M := M) ιO (FormalQSeries.constHom a) =
        FormalQSeries.constHom (ιO a) := by
    ext ν; change ιO (if ν = PosSupport.zero M then a else 0) =
      if ν = PosSupport.zero M then ιO a else 0
    split_ifs <;> simp
  rw [polyHom_eval_val num b₀ P_pol]
  simp only [map_sum, map_mul, map_pow, map_prod, hconst_map]
  exact isConvergentQSeries_sum P_pol.support fun s _ ↦
    hasSum_formalQSeries_mul (hasSum_formalQSeries_mul
      (isConvergentQSeries_constHom (ιO (P_pol.coeff s))) ((hnum b₀).pow _))
      (isConvergentQSeries_prod s.support fun α _ ↦ (hnum α).pow _)

theorem hbase_aug_eq {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (C_aug : RMAugLevelClosure C C0) (τ : HilbertHalfSpace F) :
    CommRingCat.Hom.hom (Spec.preimage ((C_aug.point τ).left ≫ C_aug.scheme.hom)) = ιO := by
  rw [Over.w (C_aug.point τ)]
  change CommRingCat.Hom.hom (Spec.preimage (Spec.map (CommRingCat.ofHom ιO))) = ιO
  rw [Spec.preimage_map]; rfl

theorem segre_ker_evK {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (C_aug : RMAugLevelClosure C C0)
    (b₀ : (b : Bool) → RMAugLevelSegreIdx P e n r i b)
    (π_W : MvPolynomial ((b : Bool) → RMAugLevelSegreIdx P e n r i b) O →+*
      Γ(C_aug.scheme.left, (rmAugLevelSegreBundle C_aug).opens b₀))
    (hπ_eval : ∀ {A : CommRingCat} {t : Spec A ⟶ C_aug.scheme.left},
      LandsIn t ((rmAugLevelSegreBundle C_aug).opens b₀) →
      ∀ P_pol, PointFn.ofSection (π_W P_pol) A t =
        MvPolynomial.eval₂Hom (CommRingCat.Hom.hom (Spec.preimage (t ≫ C_aug.scheme.hom)))
          (fun j ↦ (rmAugLevelSegreBundle C_aug).transition b₀ j A t) P_pol)
    (num : ((b : Bool) → RMAugLevelSegreIdx P e n r i b) → RMLevelTorsionQ0Ring P he hn hr i O)
    (hnum_conv : ∀ α, IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO (num α).1)
      (segreFval P e n r i α))
    (hden_ne : num b₀ ≠ 0) (P_pol : MvPolynomial ((b : Bool) → RMAugLevelSegreIdx P e n r i b) O)
    (hP : P_pol ∈ RingHom.ker π_W) :
    let _ : IsDomain (RMLevelTorsionQ0Ring P he hn hr i O) := isDomain_formalRingQ0
    let constQ := formalRingQ0ConstRingHom (rmLevelTorsionQLattice P he hn hr i)
      (rmLevelTorsionUnitSubgroup P e n r i) (rmLevelTorsionUnitSubgroup_le_totPos P e n r i) O
    let algK := algebraMap (RMLevelTorsionQ0Ring P he hn hr i O)
      (FractionRing (RMLevelTorsionQ0Ring P he hn hr i O))
    MvPolynomial.eval₂Hom (algK.comp constQ) (fun α ↦ algK (num α) / algK (num b₀)) P_pol = 0 := by
  intro _ constQ algK
  let Fval := segreFval P e n r i
  let Q_hom : RMLevelTorsionQ0Ring P he hn hr i O :=
    ∑ s ∈ P_pol.support, constQ (P_pol.coeff s) *
      (num b₀) ^ (P_pol.totalDegree - s.sum fun _ k ↦ k) * ∏ α ∈ s.support, num α ^ s α
  have hvan : ∀ τ : HilbertHalfSpace F,
      (∑ s ∈ P_pol.support, ιO (P_pol.coeff s) *
        (Fval b₀ τ) ^ (P_pol.totalDegree - s.sum fun _ k ↦ k) *
        ∏ α ∈ s.support, (Fval α τ) ^ s α) * Fval b₀ τ = 0 := fun τ ↦ by
    by_cases h0 : Fval b₀ τ = 0
    · rw [h0, mul_zero]
    · have hcoords := isHomogeneousCoords_segreFval he hn hr i C_aug τ
      have hlands : LandsIn (C_aug.point τ).left ((rmAugLevelSegreBundle C_aug).opens b₀) :=
        (hcoords.landsIn_iff_isUnit b₀).mpr (Ne.isUnit h0)
      have htrans : (fun α ↦ (rmAugLevelSegreBundle C_aug).transition b₀ α (.of ℂ)
          (C_aug.point τ).left) = fun α ↦ Fval α τ / Fval b₀ τ := funext fun α ↦ by
        simpa only [div_eq_mul_inv, Ring.inverse_eq_inv'] using
          hcoords.transition_eq_mul_inverse (Ne.isUnit h0) α
      have hev0 : MvPolynomial.eval₂ ιO (fun α ↦ Fval α τ / Fval b₀ τ) P_pol = 0 := by
        have h1 := hπ_eval hlands P_pol
        rw [hbase_aug_eq C_aug τ, htrans, show π_W P_pol = 0 from hP] at h1
        have h3 : PointFn.ofSection (0 : Γ(C_aug.scheme.left, (rmAugLevelSegreBundle C_aug).opens b₀))
            (.of ℂ) (C_aug.point τ).left = 0 := by
          rw [← map_zero π_W, hπ_eval hlands 0, map_zero]
        exact h1.symm.trans h3
      rw [← clear_denom_eval₂_field ιO (fun α ↦ Fval α τ) (Fval b₀ τ) h0 P_pol,
        hev0, mul_zero, zero_mul]
  have hprod_conv : IsConvergentQSeries
      (TateCuspData.mapFormalQSeries ιO (Q_hom * num b₀).1) 0 := by
    have h := hasSum_formalQSeries_mul (isConvergentQSeries_polyHom hnum_conv b₀ P_pol) (hnum_conv b₀)
    rw [show (fun τ ↦ (∑ s ∈ P_pol.support, ιO (P_pol.coeff s) *
        (Fval b₀ τ) ^ (P_pol.totalDegree - s.sum fun _ k ↦ k) *
        ∏ α ∈ s.support, (Fval α τ) ^ s α) * Fval b₀ τ) = 0 from funext hvan] at h
    rw [show (Q_hom * num b₀).1 = Q_hom.1 * (num b₀).1 from rfl, map_mul]
    exact h
  have hprod0 : Q_hom * num b₀ = 0 := by
    apply Subtype.ext; apply FormalQSeries.ext; funext ν
    have hmap0 := congrArg (fun f : FormalQSeries F _ ℂ ↦ f.coeff ν)
      (formalQSeries_eq_zero_of_isConvergentQSeries_zero hprod_conv)
    exact hιO (by
      change (TateCuspData.mapFormalQSeries ιO (Q_hom * num b₀).1).coeff ν = ιO 0
      rw [hmap0, map_zero]; rfl)
  have hQ0 : Q_hom = 0 := (mul_eq_zero.mp hprod0).resolve_right hden_ne
  have hcl := clear_denom_eval₂_frac constQ num (num b₀) hden_ne P_pol
  change algK (num b₀) ^ P_pol.totalDegree * _ = algK Q_hom at hcl
  rw [hQ0, map_zero] at hcl
  exact (mul_eq_zero.mp hcl).resolve_left
    (pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hden_ne))

theorem segre_evK_zero_imp_section_zero {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (C_aug : RMAugLevelClosure C C0)
    (b₀ : (b : Bool) → RMAugLevelSegreIdx P e n r i b)
    (hW : IsAffineOpen ((rmAugLevelSegreBundle C_aug).opens b₀))
    (π_W : MvPolynomial ((b : Bool) → RMAugLevelSegreIdx P e n r i b) O →+*
      Γ(C_aug.scheme.left, (rmAugLevelSegreBundle C_aug).opens b₀))
    (hπ_eval : ∀ {A : CommRingCat} {t : Spec A ⟶ C_aug.scheme.left},
      LandsIn t ((rmAugLevelSegreBundle C_aug).opens b₀) →
      ∀ P_pol, PointFn.ofSection (π_W P_pol) A t =
        MvPolynomial.eval₂Hom (CommRingCat.Hom.hom (Spec.preimage (t ≫ C_aug.scheme.hom)))
          (fun j ↦ (rmAugLevelSegreBundle C_aug).transition b₀ j A t) P_pol)
    (num : ((b : Bool) → RMAugLevelSegreIdx P e n r i b) → RMLevelTorsionQ0Ring P he hn hr i O)
    (hnum_conv : ∀ α, IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO (num α).1)
      (segreFval P e n r i α))
    (hden_ne : num b₀ ≠ 0) (P_pol : MvPolynomial ((b : Bool) → RMAugLevelSegreIdx P e n r i b) O)
    [IsDomain (RMLevelTorsionQ0Ring P he hn hr i O)]
    (hb : MvPolynomial.eval₂Hom
      ((algebraMap (RMLevelTorsionQ0Ring P he hn hr i O)
          (FractionRing (RMLevelTorsionQ0Ring P he hn hr i O))).comp
        (formalRingQ0ConstRingHom (rmLevelTorsionQLattice P he hn hr i)
          (rmLevelTorsionUnitSubgroup P e n r i) (rmLevelTorsionUnitSubgroup_le_totPos P e n r i) O))
      (fun α ↦ algebraMap _ _ (num α) / algebraMap _ _ (num b₀)) P_pol = 0) :
    π_W P_pol = 0 := by
  let constQ := formalRingQ0ConstRingHom (rmLevelTorsionQLattice P he hn hr i)
    (rmLevelTorsionUnitSubgroup P e n r i) (rmLevelTorsionUnitSubgroup_le_totPos P e n r i) O
  let algK := algebraMap (RMLevelTorsionQ0Ring P he hn hr i O)
    (FractionRing (RMLevelTorsionQ0Ring P he hn hr i O))
  let Fval := segreFval P e n r i
  let Q_hom : RMLevelTorsionQ0Ring P he hn hr i O :=
    ∑ s ∈ P_pol.support, constQ (P_pol.coeff s) *
      (num b₀) ^ (P_pol.totalDegree - s.sum fun _ k ↦ k) * ∏ α ∈ s.support, num α ^ s α
  have hQ0 : Q_hom = 0 := by
    have hcl := clear_denom_eval₂_frac constQ num (num b₀) hden_ne P_pol
    have hb' : MvPolynomial.eval₂ (algK.comp constQ)
        (fun j ↦ algK (num j) / algK (num b₀)) P_pol = 0 := hb
    change algK (num b₀) ^ P_pol.totalDegree *
      MvPolynomial.eval₂ (algK.comp constQ) (fun j ↦ algK (num j) / algK (num b₀)) P_pol =
      algK Q_hom at hcl
    rw [hb', mul_zero] at hcl
    exact IsFractionRing.injective _ _ (hcl.symm.trans (map_zero _).symm)
  have hF0 (τ : HilbertHalfSpace F) :
      ∑ s ∈ P_pol.support, ιO (P_pol.coeff s) *
        (Fval b₀ τ) ^ (P_pol.totalDegree - s.sum fun _ k ↦ k) *
        ∏ α ∈ s.support, (Fval α τ) ^ s α = 0 := by
    have hs1 := (isConvergentQSeries_polyHom hnum_conv b₀ P_pol τ).2
    change HasSum (fun ν ↦ (TateCuspData.mapFormalQSeries ιO Q_hom.1).coeff ν * eF ν.1 τ) _ at hs1
    rw [hQ0, show (0 : RMLevelTorsionQ0Ring P he hn hr i O).1 = 0 from rfl, map_zero] at hs1
    exact hs1.unique (hasSum_zero_formalQSeries τ)
  have hagree (τ : HilbertHalfSpace F)
      (hlands : LandsIn (C_aug.point τ).left ((rmAugLevelSegreBundle C_aug).opens b₀)) :
      PointFn.ofSection (π_W P_pol) (.of ℂ) (C_aug.point τ).left =
        PointFn.ofSection (0 : Γ(C_aug.scheme.left, (rmAugLevelSegreBundle C_aug).opens b₀))
          (.of ℂ) (C_aug.point τ).left := by
    have hcoords := isHomogeneousCoords_segreFval he hn hr i C_aug τ
    have hunit0 : IsUnit (Fval b₀ τ) := (hcoords.landsIn_iff_isUnit b₀).mp hlands
    have htrans : (fun α ↦ (rmAugLevelSegreBundle C_aug).transition b₀ α (.of ℂ)
        (C_aug.point τ).left) = fun α ↦ Fval α τ / Fval b₀ τ := funext fun α ↦ by
      simpa only [div_eq_mul_inv, Ring.inverse_eq_inv'] using
        hcoords.transition_eq_mul_inverse hunit0 α
    have h0 : PointFn.ofSection (0 : Γ(C_aug.scheme.left, (rmAugLevelSegreBundle C_aug).opens b₀))
        (.of ℂ) (C_aug.point τ).left = 0 := by
      rw [← map_zero π_W, hπ_eval hlands 0, map_zero]
    rw [hπ_eval hlands P_pol, hbase_aug_eq C_aug τ, htrans, h0]
    refine mul_left_cancel₀ (pow_ne_zero P_pol.totalDegree hunit0.ne_zero) ?_
    rw [mul_zero]
    exact (clear_denom_eval₂_field ιO (fun α ↦ Fval α τ) (Fval b₀ τ) hunit0.ne_zero P_pol).trans (hF0 τ)
  have h_ext := C_aug.isSeparatingFamily.pointFn_ext
    (PointFn.isRegularOn_ofSection (π_W P_pol))
    (PointFn.isRegularOn_ofSection (0 : Γ(C_aug.scheme.left, (rmAugLevelSegreBundle C_aug).opens b₀)))
    hagree Γ(C_aug.scheme.left, (rmAugLevelSegreBundle C_aug).opens b₀) hW.fromSpec
    (landsIn_fromSpec hW (𝟙 _))
  rwa [← Category.id_comp hW.fromSpec, ← Spec.map_id,
    PointFn.ofSection_map_fromSpec, PointFn.ofSection_map_fromSpec] at h_ext

end LevelSegreCoords

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
