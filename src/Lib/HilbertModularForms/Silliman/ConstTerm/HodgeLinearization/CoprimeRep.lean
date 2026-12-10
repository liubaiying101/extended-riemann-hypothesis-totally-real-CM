module

public import Lib.HilbertModularForms.Analytic.Adelic
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.BaseChangeSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.MoebiusKernelLevel
import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamondPrime
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.MoebiusKernel
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitLattice
import Lib.HilbertModularForms.Silliman.ConstTerm.RMFiberIsogeny
import Lib.Shimura.ArcExtension
import Mathlib.Algebra.Order.Star.Int
import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral

/-!
# Coprime Ideal Representatives, Level-Index Surjectivity, and Field `Pic` Descent

Removes coprimality assumptions between `Ideal.absNorm 𝔞` and the level `r ^ i * (r * r * n)`:
1. `isIntegral_abelianScheme_over_field` & `picClass_eq_of_baseChange_complex`: injectivity of
   `New.Pic A_K.left → New.Pic (A_K ×_K ℂ)` for any abelian variety over `K ↪ ℂ`.
2. `exists_coprime_narrowEquiv_ideal`: replaces any nonzero integral ideal `𝔞` with a narrowly
   equivalent integral ideal `𝔟` whose norm is coprime to any `M ≠ 0` (`𝔞 * (b) = 𝔟 * (α)` with
   `b ≠ 0` and totally positive `α : 𝓞 F`).
3. `exists_rescaled_coprime_moebius`: rescales `γ ∈ GL₂⁺(F)` to `γ' = scalar (α / b) * γ`
   preserving `γ • τ` and realizing `𝔟 • L`, with `b • rmMoebiusMap 1 γ τ = α • rmMoebiusMap 1 γ' τ`.
4. `rmLevelIndexMapOfMatrix_surjective_of_coprime`: surjectivity of `rmLevelIndexMapOfMatrix` on
   `RMLevelIndex P₀ e N` whenever `(Ideal.absNorm 𝔟).Coprime (Nat.card (RMLevelIndex P₀ e N))`.
5. `exists_pic_relation_of_rm_moebius_isogeny`: exact `Pic` relation for any complex RM fiber
   morphism realizing `rmMoebiusMap 1 γ τ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain Limits MonoidalCategory
  CartesianMonoidalCategory NumberField Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular TauCeti.NumberFieldArithmetic
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  New New.LineBundle New.Variety
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly

section PicDescentField

/-- Every abelian scheme over a field is integral. -/
theorem isIntegral_abelianScheme_over_field {K : Type} [Field K]
    (A : AbelianScheme (Spec (.of K))) : IsIntegral A.toScheme :=
  AbelianVariety.isIntegral A.toAbelianVariety

/-- **Injectivity of `New.Pic A_K.left → New.Pic (A_K ×_K ℂ)`:**
for an integral abelian variety `A_K` over a field `K ↪ ℂ`, two classes in `New.Pic A_K.left`
agreeing after base change along `specAlgMap K ℂ` are equal. -/
theorem picClass_eq_of_baseChange_complex {K : Type} [Field K] [Algebra K ℂ]
    (A_K : Over (Spec (.of K))) [New.IsAbelianScheme A_K] [IsIntegral A_K.left]
    {c₁ c₂ : New.Pic A_K.left}
    (h : c₁.pull (pullback.fst A_K.hom (specAlgMap K ℂ)) =
      c₂.pull (pullback.fst A_K.hom (specAlgMap K ℂ))) : c₁ = c₂ := by
  suffices h0 : ∀ c : New.Pic A_K.left,
      c.pull (pullback.fst A_K.hom (specAlgMap K ℂ)) = 0 → c = 0 by
    exact sub_eq_zero.mp (h0 (c₁ - c₂) (by rw [map_sub, h, sub_self]))
  intro c hc
  let f : Over.mk (specAlgMap K ℂ) ⟶ 𝟙_ (Over (Spec (.of K))) :=
    Over.homMk (specAlgMap K ℂ) (by simp)
  have : Flat f.left := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Surjective f.left := ⟨fun _ ↦ ⟨(IsLocalRing.closedPoint ℂ : Spec (.of ℂ)),
    @Subsingleton.elim (Spec (.of K)) inferInstance _ _⟩⟩
  have : QuasiCompact f.left :=
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap K ℂ))))
  let e1 : (𝟙_ (Over (Spec (.of K))) ⊗ A_K) ≅ A_K := leftUnitor A_K
  let c' : New.Pic (𝟙_ (Over (Spec (.of K))) ⊗ A_K).left := c.pull e1.hom.left
  have hpull_eq : (f ▷ A_K).left ≫ e1.hom.left =
      (pullback.snd (specAlgMap K ℂ) A_K.hom : (Over.mk (specAlgMap K ℂ) ⊗ A_K).left ⟶ A_K.left) := by
    change (f ▷ A_K ≫ (leftUnitor A_K).hom).left =
      (CartesianMonoidalCategory.snd (Over.mk (specAlgMap K ℂ)) A_K : _ ⟶ A_K).left
    congr 1
    rw [CartesianMonoidalCategory.leftUnitor_hom, CartesianMonoidalCategory.whiskerRight_snd]
  have hc' : c'.pull (f ▷ A_K).left = 0 := by
    dsimp only [c']
    rw [← New.Pic.pull_comp, hpull_eq,
      show pullback.snd (specAlgMap K ℂ) A_K.hom =
        (pullbackSymmetry (specAlgMap K ℂ) A_K.hom).hom ≫
          pullback.fst A_K.hom (specAlgMap K ℂ) by simp,
      New.Pic.pull_comp, hc, map_zero]
  have heq' := New.Variety.eq_pull_zero_section (A₀ := A_K) (A' := A_K)
    (IsPullback.id_horiz A_K.hom) f c' hc'
  have hzero_fac : (𝟙_ (Over (Spec (.of K))) ◁ (0 : A_K ⟶ A_K)).left ≫ e1.hom.left =
      (𝟙_ (Over (Spec (.of K))) ⊗ A_K).hom ≫ (AddMonObj.zero (X := A_K)).left := by
    have h1 := leftUnitor_naturality (0 : A_K ⟶ A_K)
    have h2 : (0 : A_K ⟶ A_K) = CartesianMonoidalCategory.toUnit A_K ≫ AddMonObj.zero := Hom.zero_def
    rw [← Over.comp_left, h1, h2, Over.comp_left, Over.comp_left, ← Category.assoc]
    congr 1; exact Over.w ((leftUnitor A_K).hom ≫ CartesianMonoidalCategory.toUnit A_K)
  have hc'_zero : c' = 0 := by
    rw [heq']; dsimp only [c']
    rw [← New.Pic.pull_comp, hzero_fac, New.Pic.pull_comp,
      New.Pic.eq_zero_of_isLocalRing (c.pull (AddMonObj.zero (X := A_K)).left), map_zero]
  have hinv : c = c'.pull e1.inv.left := by
    dsimp only [c']
    rw [← New.Pic.pull_comp, ← Over.comp_left, e1.inv_hom_id, Over.id_left, New.Pic.pull_id]
  rw [hinv, hc'_zero, map_zero]

end PicDescentField

section CoprimeIdealRep

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- Every nonzero integral ideal `𝔞` of `𝓞 F` is narrowly equivalent to a nonzero integral ideal
`𝔟` with `(Ideal.absNorm 𝔟).Coprime M` (`M ≠ 0`), witnessed explicitly by `b ≠ 0` and totally
positive `α : 𝓞 F` with `𝔞 * Ideal.span {(b : 𝓞 F)} = 𝔟 * Ideal.span {α}`. -/
theorem exists_coprime_narrowEquiv_ideal {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) {M : ℕ} (hM : M ≠ 0) :
    ∃ (𝔟 : Ideal (𝓞 F)) (b : ℕ) (α : 𝓞 F),
      𝔟 ≠ ⊥ ∧ (Ideal.absNorm 𝔟).Coprime M ∧ b ≠ 0 ∧ NumberField.IsTotallyPositive (α : F) ∧
      𝔞 * Ideal.span {(b : 𝓞 F)} = 𝔟 * Ideal.span {α} := by
  let 𝔫₀ : (Ideal (𝓞 F))⁰ := ⟨⊤, mem_nonZeroDivisors_of_ne_zero top_ne_bot⟩
  have hsupp_empty : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ (narrowRayModulus 𝔫₀).support := by
    intro v hv
    rw [Modulus.mem_support_iff, narrowRayModulus_finitePart] at hv
    exact v.isMaximal.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp hv))
  let mkPt : ∀ (I : Ideal (𝓞 F)), I ≠ ⊥ → integralIdealsPrimeTo (narrowRayModulus 𝔫₀) :=
    fun I hI ↦ ⟨I, mem_integralIdealsAway_iff.mpr ⟨hI, fun v hv ↦ absurd hv (hsupp_empty v)⟩⟩
  let 𝔞_pt := mkPt 𝔞 h𝔞
  obtain ⟨𝔟_sub, h𝔟_ne, hcop, hcls⟩ :=
    exists_primeTo_integralIdeal_in_rayClass hM 𝔫₀ (idealClass (narrowRayModulus 𝔫₀) 𝔞_pt)
  let 𝔟 : Ideal (𝓞 F) := 𝔟_sub.1
  let b : ℕ := Ideal.absNorm 𝔟
  have hb0 : b ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔟_ne
  have hb_ne : Ideal.span {(b : 𝓞 F)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hb0
  have hdvd : 𝔟 ∣ Ideal.span {(b : 𝓞 F)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem 𝔟).mpr (Ideal.absNorm_mem 𝔟))
  obtain ⟨𝔟', h𝔟'_eq⟩ := hdvd
  have h𝔟'_ne : 𝔟' ≠ ⊥ := fun h ↦ hb_ne (by rw [h𝔟'_eq, h, Ideal.mul_bot])
  let 𝔟_pt := mkPt 𝔟 h𝔟_ne
  let 𝔟'_pt := mkPt 𝔟' h𝔟'_ne
  let b_pt := mkPt (Ideal.span {(b : 𝓞 F)}) hb_ne
  have h𝔟_cls : idealClass (narrowRayModulus 𝔫₀) 𝔟_pt = idealClass (narrowRayModulus 𝔫₀) 𝔞_pt := by
    have : 𝔟_pt = integralIdealsPrimeToInclusion (narrowRayModulus_dvd_levelMulNat hM 𝔫₀) 𝔟_sub :=
      Subtype.ext (by simp [𝔟_pt, mkPt, 𝔟])
    rw [this, hcls]
  have hb_cls : idealClass (narrowRayModulus 𝔫₀) b_pt = 1 :=
    (idealClass_eq_one_iff_exists_generator b_pt).mpr
      ⟨(b : 𝓞 F), by simp [narrowRayModulus_finitePart, 𝔫₀], fun w _ ↦ by
        simp only [map_natCast]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0), rfl⟩
  have hprod_eq : b_pt = 𝔟_pt * 𝔟'_pt := Subtype.ext h𝔟'_eq
  have h𝔞𝔟'_cls : idealClass (narrowRayModulus 𝔫₀) (𝔞_pt * 𝔟'_pt) = 1 := by
    rw [map_mul, ← h𝔟_cls, ← map_mul, ← hprod_eq, hb_cls]
  obtain ⟨α, _, hα_pos, hα_span⟩ := (idealClass_eq_one_iff_exists_generator (𝔞_pt * 𝔟'_pt)).mp h𝔞𝔟'_cls
  have htp : NumberField.IsTotallyPositive (α : F) :=
    NumberField.isTotallyPositive_iff.mpr fun w hw ↦
      hα_pos ⟨w, hw⟩ (by simp [narrowRayModulus, mem_narrowModulus_infinitePart])
  have hα_eq : 𝔞 * 𝔟' = Ideal.span {α} := hα_span
  refine ⟨𝔟, b, α, h𝔟_ne, hcop, hb0, htp, ?_⟩
  calc 𝔞 * Ideal.span {(b : 𝓞 F)} = 𝔞 * (𝔟 * 𝔟') := by rw [h𝔟'_eq]
    _ = 𝔟 * (𝔞 * 𝔟') := by ring
    _ = 𝔟 * Ideal.span {α} := by rw [hα_eq]

/-- Rescales a Möbius matrix `γ ∈ GL₂⁺(F)` (realizing integral `𝔞`) to `γ' = scalar (α / b) * γ`
realizing a coprime narrowly equivalent ideal `𝔟` (`(Ideal.absNorm 𝔟).Coprime M`), preserving the
`ℍ^F`-action `γ' • τ = γ • τ` and satisfying `b • rmMoebiusMap 1 γ τ = α • rmMoebiusMap 1 γ' τ`. -/
theorem exists_rescaled_coprime_moebius
    {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥)
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞 • polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F))
    {M : ℕ} (hM : M ≠ 0) :
    ∃ (𝔟 : Ideal (𝓞 F)) (b : ℕ) (α : 𝓞 F) (γ' : GL (Fin 2) F),
      𝔟 ≠ ⊥ ∧ (Ideal.absNorm 𝔟).Coprime M ∧ b ≠ 0 ∧ NumberField.IsTotallyPositive (α : F) ∧
      𝔞 * Ideal.span {(b : 𝓞 F)} = 𝔟 * Ideal.span {α} ∧
      γ' ∈ GL2Plus F ∧
      (∀ τ : HilbertHalfSpace F, γ' • τ = γ • τ) ∧
      (∀ v : Fin 2 → F,
        v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
          v ᵥ* (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
            𝔟 • polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F)) ∧
      (∀ (τ : HilbertHalfSpace F) (z : RMComplexSpace F),
        rmIntAction (b : 𝓞 F) (rmMoebiusMap 1 γ τ z) =
          rmIntAction α (rmMoebiusMap 1 γ' τ z)) := by
  obtain ⟨𝔟, b, α, h𝔟_ne, hcop, hb0, hα_pos, hideal⟩ :=
    exists_coprime_narrowEquiv_ideal h𝔞 hM
  have hbF : (b : F) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hαF : (α : F) ≠ 0 := fun h ↦ by
    have := NumberField.isTotallyPositive_iff.mp hα_pos
      (Classical.arbitrary (InfinitePlace F)) (IsTotallyReal.isReal _)
    simp [h] at this
  let c : Fˣ := Units.mk0 ((α : F) / (b : F)) (div_ne_zero hαF hbF)
  let γ' : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) c * γ
  have hγ' : γ' ∈ GL2Plus F := mul_mem (scalarGLF_mem_GL2Plus c) hγ
  have hsmul : ∀ τ : HilbertHalfSpace F, γ' • τ = γ • τ := fun τ ↦ scalarGLF_mul_smul c γ τ
  have hγ'_inv : (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) =
      ((b : F) / (α : F)) • (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) := by
    have h1 : γ'⁻¹ = γ⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ := by
      simp [γ', map_inv]
    have hsc : (Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ : Matrix (Fin 2) (Fin 2) F) =
        ((b : F) / (α : F)) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      change Matrix.scalar (Fin 2) ((c⁻¹ : Fˣ) : F) = _
      rw [Matrix.scalar_apply]
      ext i j; fin_cases i <;> fin_cases j <;> simp [c]
    rw [← Matrix.coe_units_inv, h1, Units.val_mul, hsc, Matrix.mul_smul, Matrix.mul_one,
      Matrix.coe_units_inv]
  have hfrac : (𝔞 : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ (b : F) =
      (𝔟 : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) := by
    have hcoe := congrArg (fun I : Ideal (𝓞 F) ↦ (I : FractionalIdeal (𝓞 F)⁰ F)) hideal
    simpa only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
      map_natCast] using hcoe
  have hlat' : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔟 • polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) := fun v ↦ by
    rw [hlat v, mem_ideal_smul_polarizationLattice_iff, mem_ideal_smul_polarizationLattice_iff,
      hγ'_inv, Matrix.vecMul_smul]
    have hscale (J : FractionalIdeal (𝓞 F)⁰ F) (x : F) :
        x ∈ (𝔞 : FractionalIdeal (𝓞 F)⁰ F) * J ↔
          ((b : F) / (α : F)) * x ∈ (𝔟 : FractionalIdeal (𝓞 F)⁰ F) * J := by
      have h1 : x ∈ (𝔞 : FractionalIdeal (𝓞 F)⁰ F) * J ↔
          (b : F) * x ∈ ((𝔞 : FractionalIdeal (𝓞 F)⁰ F) *
            FractionalIdeal.spanSingleton (𝓞 F)⁰ (b : F)) * J := by
        rw [show (𝔞 : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ (b : F) * J =
            FractionalIdeal.spanSingleton (𝓞 F)⁰ (b : F) * ((𝔞 : FractionalIdeal (𝓞 F)⁰ F) * J)
            by ring, FractionalIdeal.mem_singleton_mul]
        exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by rwa [mul_left_cancel₀ hbF hyx]⟩
      have h2 : ((b : F) / (α : F)) * x ∈ (𝔟 : FractionalIdeal (𝓞 F)⁰ F) * J ↔
          (b : F) * x ∈ ((𝔟 : FractionalIdeal (𝓞 F)⁰ F) *
            FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F)) * J := by
        rw [show (𝔟 : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) * J =
            FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) * ((𝔟 : FractionalIdeal (𝓞 F)⁰ F) * J)
            by ring, FractionalIdeal.mem_singleton_mul]
        refine ⟨fun hx ↦ ⟨((b : F) / (α : F)) * x, hx, by field_simp [hαF]⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
        have : y = ((b : F) / (α : F)) * x := by
          apply mul_left_cancel₀ hαF; rw [← hyx]; field_simp [hαF]
        rwa [← this]
      rw [h1, h2, hfrac]
    refine and_congr ?_ (by simpa only [Pi.smul_apply, smul_eq_mul] using hscale _ _)
    simpa only [Pi.smul_apply, smul_eq_mul, mul_one] using hscale 1 ((v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)) 0)
  have hmoeb : ∀ (τ : HilbertHalfSpace F) (z : RMComplexSpace F),
      rmIntAction (b : 𝓞 F) (rmMoebiusMap 1 γ τ z) =
        rmIntAction α (rmMoebiusMap 1 γ' τ z) := fun τ z ↦ by
    ext w
    simp only [rmIntAction, rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, map_one, Complex.ofReal_one,
      one_div]
    have hden : UpperHalfPlane.denom (toGLReal w γ') (τ w) =
        (realEmb w (c : F) : ℂ) * UpperHalfPlane.denom (toGLReal w γ) (τ w) := by
      have hmul : (toGLReal w γ' : Matrix (Fin 2) (Fin 2) ℝ) =
          (realEmb w (c : F)) • (toGLReal w γ : Matrix (Fin 2) (Fin 2) ℝ) := by
        have h1 : toGLReal w γ' =
            toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * toGLReal w γ := by simp [γ']
        rw [h1, Units.val_mul]
        have hsc : (toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) c) : Matrix (Fin 2) (Fin 2) ℝ) =
            (realEmb w (c : F)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [toGLReal, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]
        rw [hsc, Matrix.smul_mul, Matrix.one_mul]
      simp only [UpperHalfPlane.denom, hmul, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    have hc_w : (realEmb w (c : F) : ℂ) = (realEmb w (α : F) : ℂ) / (b : ℂ) := by
      simp [c, map_div₀]
    have hden0 : UpperHalfPlane.denom (toGLReal w γ) (τ w) ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
    have hα_w0 : (realEmb w (α : F) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb w)).mpr hαF)
    have hb_c0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
    rw [hden, hc_w]
    simp only [map_natCast, Complex.ofReal_natCast]
    field_simp [hden0, hα_w0, hb_c0]
  exact ⟨𝔟, b, α, γ', h𝔟_ne, hcop, hb0, hα_pos, hideal, hγ', hsmul, hlat', hmoeb⟩

omit [NumberField.IsTotallyReal F] in
/-- When `v ∈ L ↔ v ᵥ* γ⁻¹ ∈ 𝔟 • L` and `(Ideal.absNorm 𝔟).Coprime (Nat.card (RMLevelIndex P₀ e N))`,
the matrix-induced endomorphism `rmLevelIndexMapOfMatrix P₀ e N γ⁻¹ hM` is surjective. -/
theorem rmLevelIndexMapOfMatrix_surjective_of_coprime
    (P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (N : ℕ) [Finite (RMLevelIndex P₀ e N)]
    {γ : GL (Fin 2) F} {𝔟 : Ideal (𝓞 F)}
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔟 • polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F))
    (hM : ∀ v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F),
      v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F))
    (hcop : (Ideal.absNorm 𝔟).Coprime (Nat.card (RMLevelIndex P₀ e N))) :
    Function.Surjective
      (rmLevelIndexMapOfMatrix P₀ e N (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) hM) := by
  let d : ℕ := Ideal.absNorm 𝔟
  let M_d : Matrix (Fin 2) (Fin 2) F := (d : F) • (γ : Matrix (Fin 2) (Fin 2) F)
  have hM_d : ∀ v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F),
      v ᵥ* M_d ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) := fun v hv ↦ by
    rw [Matrix.vecMul_smul]
    exact absNorm_smul_vecMul_mem_polarizationLattice hlat hv
  let f := rmLevelIndexMapOfMatrix P₀ e N (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) hM
  let g := rmLevelIndexMapOfMatrix P₀ e N M_d hM_d
  have hfg : ∀ ω : RMLevelIndex P₀ e N, f (g ω) = (d : ℤ) • ω := fun ω ↦ by
    rcases ω with ⟨a, b⟩
    let x : rmDualIdeal0 P₀ e N := Quotient.out a
    let y : rmDualIdeal1 e N := Quotient.out b
    have ha : a = Submodule.Quotient.mk x := (Quotient.out_eq a).symm
    have hb : b = Submodule.Quotient.mk y := (Quotient.out_eq b).symm
    rw [ha, hb]
    dsimp only [f, g]
    rw [rmLevelIndexMapOfMatrix_mk, rmLevelIndexMapOfMatrix_mk]
    have hmul : M_d * (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) = (d : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      dsimp only [M_d]
      rw [Matrix.smul_mul, ← Matrix.coe_units_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hvec : (![x.1, y.1] ᵥ* M_d) ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) =
        (d : F) • ![x.1, y.1] := by
      rw [Matrix.vecMul_vecMul, hmul, Matrix.vecMul_smul, Matrix.vecMul_one]
    have hv : ![(![x.1, y.1] ᵥ* M_d) 0, (![x.1, y.1] ᵥ* M_d) 1] = ![x.1, y.1] ᵥ* M_d := by
      ext i; fin_cases i <;> rfl
    apply Prod.ext
    · dsimp only [Prod.smul_fst]
      rw [← Submodule.Quotient.mk_smul (R := ℤ)]; congr 1; apply Subtype.ext
      have h0 := congrFun hvec 0
      simpa [hv, Matrix.vecMul_vecMul, zsmul_eq_mul] using h0
    · dsimp only [Prod.smul_snd]
      rw [← Submodule.Quotient.mk_smul (R := ℤ)]; congr 1; apply Subtype.ext
      have h1 := congrFun hvec 1
      simpa [hv, Matrix.vecMul_vecMul, zsmul_eq_mul] using h1
  let K_card : ℕ := Nat.card (RMLevelIndex P₀ e N)
  have hbez : (d : ℤ) * (Nat.gcdA d K_card) + (K_card : ℤ) * (Nat.gcdB d K_card) = 1 := by
    have := Nat.gcd_eq_gcd_ab d K_card
    rw [hcop.gcd_eq_one] at this; exact this.symm
  have hcard_zero : ∀ ω : RMLevelIndex P₀ e N, (K_card : ℤ) • ω = 0 := fun ω ↦ by
    rw [natCast_zsmul]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard ω)
  intro ω
  refine ⟨(Nat.gcdA d K_card) • g ω, ?_⟩
  rw [map_zsmul, hfg ω, smul_smul, mul_comm (Nat.gcdA d K_card) (d : ℤ)]
  have h1 : (d : ℤ) * Nat.gcdA d K_card = 1 - Nat.gcdB d K_card * (K_card : ℤ) := by linarith
  rw [h1, sub_smul, one_zsmul, mul_smul, hcard_zero ω, smul_zero, sub_zero]

/-- Any complex fiber morphism `φ : X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU (γ • τ))` realizing
`rmMoebiusMap 1 γ τ` satisfies the exact RM Möbius Picard relation from
`exists_rm_fiber_isogeny_of_linear`. -/
theorem exists_pic_relation_of_rm_moebius_isogeny
    {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P₀ p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} (hpad : RMHasPadding F r 1) {i : ℕ}
    [Fintype (RMLevelIndex P₀ e (r * r * n))]
    [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex P₀ e (r * r * n)) : O))
    {C : RMLevelClosure P₀ he hn hr (by omega) i ιO}
    (X : RMConcreteFamily P₀ he hn hr (by omega) i ιO C)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hM : ∀ v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F),
      v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F))
    (τ : HilbertHalfSpace F)
    (φ : X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU (γ • τ)))
    (hφ_exp : ∀ z : RMComplexSpace F,
      (X.u τ).expMap z ≫ φ = (X.u (γ • τ)).expMap (rmMoebiusMap 1 γ τ z)) :
    ∃ (q : ℕ) (a : 𝓞 F), q ≠ 0 ∧ NumberField.IsTotallyPositive (a : F) ∧
      (4 * q) • ((X.fiberBundle (X.ηU (γ • τ))).picClass.pull φ.left) +
        2 • ((X.fiberBundle (X.ηU τ)).picClass.pull (a • 𝟙 (X.fiber (X.ηU τ))).left) +
        2 • (X.fiberBundle (X.ηU τ)).picClass =
        2 • ((X.fiberBundle (X.ηU τ)).picClass.pull ((a + 1) • 𝟙 (X.fiber (X.ηU τ))).left) := by
  have hF_lat : ∀ l ∈ rmLattice P₀ τ, rmMoebiusMap 1 γ τ l ∈ rmLattice P₀ (γ • τ) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [rmMoebiusMap_rmPeriodMap 1 hγ, one_smul]
    exact ⟨_, hM v hv, rfl⟩
  obtain ⟨q, a, hq0, ha_pos, hriem⟩ :=
    exists_nat_rmAutomorphyForm_moebius_self e (r * r * n) one_ne_zero hγ τ
  obtain ⟨φ₀, -, -, hφ₀_exp, hpic⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := hr3) hpad hT X X τ (γ • τ)
      (rmMoebiusMap 1 γ τ) hF_lat (rmMoebiusMap_smul _ _ _) hq0 ha_pos (by simpa using hriem)
  have hunit {Y : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) :
      toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by
    apply OverMorphism.ext; simp [ValuativeArc.genericPt]
  have hφ_eq : φ = φ₀ := by
    refine (isSeparatingFamily_atGeneric_of_surjective (X.u τ).surjective).hom_ext fun z ↦ ?_
    simp_rw [hunit]; rw [hφ_exp z, hφ₀_exp z]
  exact ⟨q, a, hq0, ha_pos, hφ_eq ▸ hpic⟩

end CoprimeIdealRep

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
