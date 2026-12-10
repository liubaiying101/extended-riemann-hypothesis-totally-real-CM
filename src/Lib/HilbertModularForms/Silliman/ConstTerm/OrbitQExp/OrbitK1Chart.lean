module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ScaleAct
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1TorsChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.PiProductAffineHolomorphic
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexFunctionFieldEval
import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionCover
import Mathlib.Tactic.HaveI
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Global Affine Coordinate Chart on `orbitK1Scheme` (`OrbitK1Chart`)

Assembles a single `g`-independent affine open chart `W_K1 ⊆ orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)`
containing the generic point `point τ₀` (hence also `point τ₀ ≫ orbitK1ScaleAct a` for EVERY `a`),
with a surjective `M.OGlob`-algebra presentation `π_K1 : MvPolynomial (OrbitK1GenIdx M 𝔫 c₀) M.OGlob →+* Γ(U', W_K1)`
evaluating explicitly on `point τ ≫ orbitK1ScaleAct a` via `rmLevelThetaCoord`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  New New.PointFn New.Variety Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section OrbitK1Chart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Generator index for the global affine chart on `orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)`. -/
inductive OrbitK1GenIdx (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Type
  | ab (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
      (g : OrbitΩ M (orbitClass 𝔫 c₀ j.2) → OrbitT M (orbitClass 𝔫 c₀ j.2))
  | abInv (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
  | tors (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2))
      (s : OrbitT M (orbitClass 𝔫 c₀ j.2))

/-- Explicit complex evaluation map on `OrbitK1GenIdx M 𝔫 c₀` at `(a, τ)`. -/
def orbitK1GenVal (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {τ₀ : HilbertHalfSpace F}
    (uab : ∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
      FactorUabChart M (orbitClass 𝔫 c₀ j.2) (orbitElem M 𝔫 c₀ j.1 j.2 • τ₀))
    (tors : ∀ (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2)),
      FactorTorsChart M 𝔫 (orbitClass 𝔫 c₀ j.2) (uab j) t)
    (a : (ZMod (pPartNorm p 𝔫))ˣ) (τ : HilbertHalfSpace F) : OrbitK1GenIdx M 𝔫 c₀ → ℂ
  | .ab j g => orbitAbRatio M (orbitClass 𝔫 c₀ j.2) (uab j).s₀ (orbitElem M 𝔫 c₀ j.1 j.2 • τ) g
  | .abInv j => (MvPolynomial.eval₂ M.ιO
      (orbitAbRatio M (orbitClass 𝔫 c₀ j.2) (uab j).s₀ (orbitElem M 𝔫 c₀ j.1 j.2 • τ)) (uab j).P_r)⁻¹
  | .tors j t s =>
      let c_j := orbitClass 𝔫 c₀ j.2
      let τ_j := orbitElem M 𝔫 c₀ j.1 j.2 • τ
      let t' := muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a)) t
      rmLevelThetaCoord (P.t c_j) (M.e c_j) 1 (M.r c_j) τ_j s (rmPeriodMap τ_j ![0, muTorsRep t']) *
        (rmLevelThetaCoord (P.t c_j) (M.e c_j) 1 (M.r c_j) τ_j (tors j t).s₀
          (rmPeriodMap τ_j ![0, muTorsRep t']))⁻¹

/-- Global affine coordinate chart data on `orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)`. -/
structure OrbitK1ChartData (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) where
  τ₀ : HilbertHalfSpace F
  hτ₀_gen : letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ₀).left (IsLocalRing.closedPoint ℂ) =
      genericPoint (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫))
  uab : ∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
    FactorUabChart M (orbitClass 𝔫 c₀ j.2) (orbitElem M 𝔫 c₀ j.1 j.2 • τ₀)
  tors : ∀ (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2)),
    FactorTorsChart M 𝔫 (orbitClass 𝔫 c₀ j.2) (uab j) t
  W_K1 : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).Opens
  hW_K1_aff : IsAffineOpen W_K1
  hW_K1_le_inl : ∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
    W_K1 ≤ ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inl j)).left ⁻¹ᵁ (uab j).W_Uab
  hW_K1_pt : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ₀).left W_K1
  hW_K1_pt_scale : ∀ a : (ZMod (pPartNorm p 𝔫))ˣ,
    LandsIn (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ₀).left ≫
      (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom) W_K1
  hW_K1_iff_scale : ∀ (a : (ZMod (pPartNorm p 𝔫))ˣ) (τ : HilbertHalfSpace F),
    LandsIn (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left ≫
        (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom) W_K1 ↔
      (∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
        LandsIn ((M.X (orbitClass 𝔫 c₀ j.2)).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • τ)) (uab j).W_Uab) ∧
      (∀ (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2)),
        rmLevelThetaCoord (P.t (orbitClass 𝔫 c₀ j.2)) (M.e (orbitClass 𝔫 c₀ j.2)) 1
          (M.r (orbitClass 𝔫 c₀ j.2)) (orbitElem M 𝔫 c₀ j.1 j.2 • τ) (tors j t).s₀
          (rmPeriodMap (orbitElem M 𝔫 c₀ j.1 j.2 • τ)
            ![0, muTorsRep (muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a)) t)]) ≠ 0)
  hW_K1_nhd : ∀ τ, LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left W_K1 →
    ∀ᶠ z in 𝓝 (fun w ↦ (τ w : ℂ)),
      LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left W_K1
  π_K1 : MvPolynomial (OrbitK1GenIdx M 𝔫 c₀) M.OGlob →+*
    Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), W_K1)
  hπ_K1_surj : Function.Surjective π_K1
  hπ_K1_C : ∀ o : M.OGlob, π_K1 (MvPolynomial.C o) =
    (orbitK1Base M 𝔫 c₀ (muLine P 𝔫)).appLE ⊤ W_K1 (fun _ _ ↦ trivial)
      ((Scheme.ΓSpecIso (.of M.OGlob)).inv o)
  hπ_K1_eval_scale : ∀ (a : (ZMod (pPartNorm p 𝔫))ˣ) (τ : HilbertHalfSpace F)
      (_ : LandsIn (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left ≫
        (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom) W_K1) (Q),
    ofSection (π_K1 Q) (.of ℂ) (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left ≫
        (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom) =
      MvPolynomial.eval₂ M.ιO (orbitK1GenVal M 𝔫 c₀ uab tors a τ) Q

private lemma mem_finsetInf_opens_k1 {Z : Scheme.{0}} {α : Type*} (s : Finset α)
    (U : α → Z.Opens) (x : Z) : x ∈ s.inf U ↔ ∀ a ∈ s, x ∈ U a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih => rw [Finset.inf_insert, TopologicalSpace.Opens.mem_inf, ih]; simp

private lemma orbitK1_proj_inr_comp_structureMap (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (t : ↥(muLine P 𝔫 (orbitClass 𝔫 c₀ j.2))) :
    ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inr ⟨j, t⟩)).left ≫
        (rmMTorsion (M.X (orbitClass 𝔫 c₀ j.2)) (torsNorm_ne_zero 𝔫)).structureMap =
      ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inl j)).left := by
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let c_j := orbitClass 𝔫 c₀ j.2
  have : IsProper (M.C c_j).scheme.hom := (rmLevelClosure_proper_and_noetherian _ _ _ _ _ _ _ _).1
  let G : Over (Spec (.of M.OGlob)) := orbitK1Target M 𝔫 c₀ (muLine P 𝔫) (Sum.inl j)
  have : IsSeparated G.hom := MorphismProperty.comp_mem @IsSeparated _ _ inferInstance inferInstance
  let f : (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).scheme ⟶ G :=
    Over.homMk (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inr ⟨j, t⟩)).left ≫
        (rmMTorsion (M.X c_j) (torsNorm_ne_zero 𝔫)).structureMap)
      (by rw [Category.assoc]; exact Over.w ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inr ⟨j, t⟩)))
  exact congrArg Over.Hom.left (New.IsSeparatingFamily.hom_ext
    (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).isSeparatingFamily fun τ ↦ Over.OverMorphism.ext <| by
      change ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left ≫
          ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inr ⟨j, t⟩)).left ≫
            (rmMTorsion (M.X c_j) (torsNorm_ne_zero 𝔫)).structureMap =
        ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left ≫
          ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inl j)).left
      rw [← Category.assoc, ← Over.comp_left, ← Over.comp_left,
        ReducedClosure.point_comp_proj, ReducedClosure.point_comp_proj]
      exact rmTorsionComplexPt_comp_structureMap M 𝔫 c_j t.1 (orbitElem M 𝔫 c₀ j.1 j.2 • τ) :
    f = (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inl j))

/-- Unscaled evaluation corollary of `OrbitK1ChartData.hπ_K1_eval_scale` at `a = 1`. -/
theorem OrbitK1ChartData.hπ_K1_eval_one {M : S7CommonGlobalModels P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F} (ch : OrbitK1ChartData M 𝔫 c₀)
    (τ : HilbertHalfSpace F)
    (hlands : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left ch.W_K1)
    (Q : MvPolynomial (OrbitK1GenIdx M 𝔫 c₀) M.OGlob) :
    ofSection (ch.π_K1 Q) (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left =
      MvPolynomial.eval₂ M.ιO (orbitK1GenVal M 𝔫 c₀ ch.uab ch.tors 1 τ) Q := by
  have hone : (orbitK1ScaleAct M 𝔫 c₀ 1).asIso.hom = 𝟙 _ := by rw [map_one]; rfl
  have h1 : LandsIn (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left ≫
      (orbitK1ScaleAct M 𝔫 c₀ 1).asIso.hom) ch.W_K1 := by rwa [hone, Category.comp_id]
  simpa only [hone, Category.comp_id] using ch.hπ_K1_eval_scale 1 τ h1 Q

/-- Existence of `OrbitK1ChartData M 𝔫 c₀`. -/
theorem exists_orbitK1ChartData (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Nonempty (OrbitK1ChartData M 𝔫 c₀) := by
  classical
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let C := orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)
  obtain ⟨τ₀, -, hdense⟩ := exists_generic_orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)
  have hτ₀_gen : (C.point τ₀).left (IsLocalRing.closedPoint ℂ) =
      genericPoint (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    ((genericPoint_spec (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫))).eq (by
      rw [isGenericPoint_def, ← Set.univ_subset_iff, ← hdense.closure_range]
      exact closure_minimal (by rintro _ ⟨⟨⟩, rfl⟩; exact subset_closure rfl) isClosed_closure)).symm
  let uab (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := (exists_factorUabChart M (orbitClass 𝔫 c₀ j.2) (orbitElem M 𝔫 c₀ j.1 j.2 • τ₀)).some
  let tors (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2)) :=
    (exists_factorTorsChart M 𝔫 (orbitClass 𝔫 c₀ j.2) (uab j) t).some
  let mkMu {c : NarrowClassGroup F} (t : MuTorsIdx P 𝔫 c) : ↥(muLine P 𝔫 c) := ⟨muTorsToTorsIdx P 𝔫 c t, ⟨t, rfl⟩⟩
  have hmkMu_ch {c : NarrowClassGroup F} (t : MuTorsIdx P 𝔫 c) : (mkMu t).2.choose = t :=
    muTorsToTorsIdx_injective P 𝔫 c (mkMu t).2.choose_spec
  let : Fintype (OrbitK1Idx M 𝔫 c₀ (muLine P 𝔫)) := Fintype.ofFinite _
  let U_fac : (k : OrbitK1Idx M 𝔫 c₀ (muLine P 𝔫)) → (orbitK1Target M 𝔫 c₀ (muLine P 𝔫) k).left.Opens
    | Sum.inl j => (uab j).W_Uab
    | Sum.inr ⟨j, t⟩ => (tors j t.2.choose).U_tors
  have hU_fac_aff : ∀ k, IsAffineOpen (U_fac k)
    | Sum.inl j => (uab j).hW_Uab_aff
    | Sum.inr ⟨j, t⟩ => (tors j t.2.choose).hU_tors_aff
  let V_prod : (∏ᶜ orbitK1Target M 𝔫 c₀ (muLine P 𝔫)).left.Opens :=
    Finset.univ.inf fun k ↦ (Pi.π (orbitK1Target M 𝔫 c₀ (muLine P 𝔫)) k).left ⁻¹ᵁ U_fac k
  obtain ⟨hV_prod_aff, hV_prod_gen⟩ := isAffineOpen_pi_inf_opens (orbitK1Target M 𝔫 c₀ (muLine P 𝔫)) U_fac hU_fac_aff
  let ι : orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫) ⟶ (∏ᶜ orbitK1Target M 𝔫 c₀ (muLine P 𝔫)).left := C.incl.left
  let W_K1 : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).Opens := ι ⁻¹ᵁ V_prod
  have hW_K1_aff : IsAffineOpen W_K1 := hV_prod_aff.preimage ι
  have hW_K1_le (k : OrbitK1Idx M 𝔫 c₀ (muLine P 𝔫)) : W_K1 ≤ (C.proj k).left ⁻¹ᵁ U_fac k := fun x hx ↦
    (mem_finsetInf_opens_k1 Finset.univ _ (ι x)).mp hx k (Finset.mem_univ k)
  have hU_fac_inr (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2)) :
      U_fac (Sum.inr ⟨j, mkMu t⟩) = (tors j t).U_tors :=
    congrArg (fun x ↦ (tors j x).U_tors) (hmkMu_ch t)
  have hW_K1_le_inr (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2)) :
      W_K1 ≤ (C.proj (Sum.inr ⟨j, mkMu t⟩)).left ⁻¹ᵁ (tors j t).U_tors := by
    rw [← hU_fac_inr j t]; exact hW_K1_le (Sum.inr ⟨j, mkMu t⟩)
  let baseHom : M.OGlob →+* Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), W_K1) :=
    ((orbitK1Base M 𝔫 c₀ (muLine P 𝔫)).appLE ⊤ W_K1 (fun _ _ ↦ trivial)).hom.comp
      (Scheme.ΓSpecIso (.of M.OGlob)).inv.hom
  let genMap : OrbitK1GenIdx M 𝔫 c₀ → Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), W_K1)
    | .ab j g => (C.proj (Sum.inl j)).left.appLE (uab j).W_Uab W_K1 (hW_K1_le (Sum.inl j)) ((uab j).π_Uab (MvPolynomial.X (Sum.inl g)))
    | .abInv j => (C.proj (Sum.inl j)).left.appLE (uab j).W_Uab W_K1 (hW_K1_le (Sum.inl j)) ((uab j).π_Uab (MvPolynomial.X (Sum.inr ())))
    | .tors j t s => (C.proj (Sum.inr ⟨j, mkMu t⟩)).left.appLE (tors j t).U_tors W_K1 (hW_K1_le_inr j t) ((tors j t).π_tors (MvPolynomial.X s))
  let π_K1 : MvPolynomial (OrbitK1GenIdx M 𝔫 c₀) M.OGlob →+* Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), W_K1) := MvPolynomial.eval₂Hom baseHom genMap
  have happ_congr {X Y : Scheme.{0}} {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂) {U V}
      (h1 : V ≤ f₁ ⁻¹ᵁ U) (h2 : V ≤ f₂ ⁻¹ᵁ U) (x : Γ(Y, U)) :
      f₁.appLE U V h1 x = f₂.appLE U V h2 x := by subst hf; rfl
  have hπ_K1_surj : Function.Surjective π_K1 := by
    let P_prod := ∏ᶜ orbitK1Target M 𝔫 c₀ (muLine P 𝔫)
    let : Algebra M.OGlob Γ(P_prod.left, V_prod) :=
      ((Scheme.ΓSpecIso (.of M.OGlob)).inv ≫ P_prod.hom.appLE ⊤ V_prod (fun _ _ ↦ trivial)).hom.toAlgebra
    let : Algebra M.OGlob Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), W_K1) := baseHom.toAlgebra
    let ιAlg : Γ(P_prod.left, V_prod) →ₐ[M.OGlob]
        Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), W_K1) :=
      { (ι.app V_prod).hom with
        commutes' := fun o ↦ by
          change (ι.app V_prod) (P_prod.hom.appLE ⊤ V_prod (fun _ _ ↦ trivial)
            ((Scheme.ΓSpecIso (.of M.OGlob)).inv o)) = baseHom o
          rw [Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply]
          have hcomp := Scheme.Hom.appLE_comp_appLE ι P_prod.hom ⊤ V_prod (ι ⁻¹ᵁ V_prod) (fun _ _ ↦ trivial) le_rfl
          rw [hcomp]; exact happ_congr C.incl.w _ _ _ }
    let S_img : Subalgebra M.OGlob Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), W_K1) :=
      (MvPolynomial.aeval genMap : MvPolynomial (OrbitK1GenIdx M 𝔫 c₀) M.OGlob →ₐ[M.OGlob] _).range
    have hinl_mem (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (a : Γ((M.X (orbitClass 𝔫 c₀ j.2)).U_ab.toScheme, (uab j).W_Uab)) :
        (C.proj (Sum.inl j)).left.appLE (uab j).W_Uab W_K1 (hW_K1_le (Sum.inl j)) a ∈ S_img := by
      obtain ⟨Q, rfl⟩ := (uab j).hπ_Uab_surj a
      induction Q using MvPolynomial.induction_on with
      | C o =>
        rw [(uab j).hπ_Uab_C o, ← ConcreteCategory.comp_apply]
        have hcomp := Scheme.Hom.appLE_comp_appLE (C.proj (Sum.inl j)).left
          ((M.X (orbitClass 𝔫 c₀ j.2)).U_ab.ι ≫ (M.C (orbitClass 𝔫 c₀ j.2)).scheme.hom) ⊤ (uab j).W_Uab W_K1
          (fun _ _ ↦ trivial) (hW_K1_le (Sum.inl j))
        have hwj : (C.proj (Sum.inl j)).left ≫
            ((M.X (orbitClass 𝔫 c₀ j.2)).U_ab.ι ≫ (M.C (orbitClass 𝔫 c₀ j.2)).scheme.hom) =
            orbitK1Base M 𝔫 c₀ (muLine P 𝔫) := (C.proj (Sum.inl j)).w
        rw [hcomp, happ_congr hwj (U := ⊤) _ (fun _ _ ↦ trivial)]
        exact S_img.algebraMap_mem o
      | add p q hp hq => rw [map_add, map_add]; exact S_img.add_mem hp hq
      | mul_X p k hp =>
        rw [map_mul, map_mul]; refine S_img.mul_mem hp ?_
        rcases k with g | ⟨⟩
        · exact ⟨MvPolynomial.X (.ab j g), MvPolynomial.aeval_X genMap _⟩
        · exact ⟨MvPolynomial.X (.abInv j), MvPolynomial.aeval_X genMap _⟩
    have hfac_mem (k : OrbitK1Idx M 𝔫 c₀ (muLine P 𝔫)) (a : Γ((orbitK1Target M 𝔫 c₀ (muLine P 𝔫) k).left, U_fac k)) :
        ιAlg ((Pi.π (orbitK1Target M 𝔫 c₀ (muLine P 𝔫)) k).left.appLE (U_fac k) V_prod
          (Finset.inf_le (f := fun l ↦ (Pi.π (orbitK1Target M 𝔫 c₀ (muLine P 𝔫)) l).left ⁻¹ᵁ U_fac l) (Finset.mem_univ k)) a) ∈ S_img := by
      have happ : ιAlg ((Pi.π (orbitK1Target M 𝔫 c₀ (muLine P 𝔫)) k).left.appLE (U_fac k) V_prod
            (Finset.inf_le (f := fun l ↦ (Pi.π (orbitK1Target M 𝔫 c₀ (muLine P 𝔫)) l).left ⁻¹ᵁ U_fac l) (Finset.mem_univ k)) a) =
          (C.proj k).left.appLE (U_fac k) W_K1 (hW_K1_le k) a := by
        change (ι.app V_prod) _ = _; rw [Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply,
          Scheme.Hom.appLE_comp_appLE]; rfl
      rw [happ]; rcases k with j | ⟨j, ⟨_, ⟨u, rfl⟩⟩⟩
      · exact hinl_mem j a
      · have hUeq : U_fac (Sum.inr ⟨j, mkMu u⟩) = (tors j u).U_tors := hU_fac_inr j u
        let a' : Γ((rmMTorsion (M.X (orbitClass 𝔫 c₀ j.2)) (torsNorm_ne_zero 𝔫)).toOver.left, (tors j u).U_tors) :=
          (rmMTorsion _ _).toOver.left.presheaf.map (eqToHom hUeq.symm).op a
        have happ_eqU {X Y : Scheme.{0}} (f : X ⟶ Y) {U₁ U₂ : Y.Opens} (hU : U₁ = U₂)
            {V : X.Opens} (h1 : V ≤ f ⁻¹ᵁ U₁) (h2 : V ≤ f ⁻¹ᵁ U₂) (x : Γ(Y, U₁)) :
            f.appLE U₁ V h1 x = f.appLE U₂ V h2 (Y.presheaf.map (eqToHom hU.symm).op x) := by
          subst hU; simp
        have ha_eq : (C.proj (Sum.inr ⟨j, mkMu u⟩)).left.appLE (U_fac (Sum.inr ⟨j, mkMu u⟩)) W_K1
            (hW_K1_le (Sum.inr ⟨j, mkMu u⟩)) a =
            (C.proj (Sum.inr ⟨j, mkMu u⟩)).left.appLE (tors j u).U_tors W_K1 (hW_K1_le_inr j u) a' :=
          happ_eqU (C.proj (Sum.inr ⟨j, mkMu u⟩)).left hUeq _ _ a
        rw [ha_eq]; obtain ⟨Q, hQ⟩ := (tors j u).hπ_tors_surj a'; rw [← hQ]; clear hQ
        induction Q using MvPolynomial.induction_on with
        | C b =>
          rw [(tors j u).hπ_tors_C b, ← ConcreteCategory.comp_apply]
          have hcomp := Scheme.Hom.appLE_comp_appLE (C.proj (Sum.inr ⟨j, mkMu u⟩)).left
            (rmMTorsion (M.X (orbitClass 𝔫 c₀ j.2)) (torsNorm_ne_zero 𝔫)).structureMap
            (uab j).W_Uab (tors j u).U_tors W_K1 (tors j u).hU_tors_le (hW_K1_le_inr j u)
          rw [hcomp, happ_congr (orbitK1_proj_inr_comp_structureMap M 𝔫 c₀ j (mkMu u)) _ (hW_K1_le (Sum.inl j))]
          exact hinl_mem j b
        | add p q hp hq => rw [map_add, map_add]; exact S_img.add_mem hp hq
        | mul_X p s hp =>
          rw [map_mul, map_mul]
          exact S_img.mul_mem hp ⟨MvPolynomial.X (.tors j u s), MvPolynomial.aeval_X genMap _⟩
    have htop : S_img = ⊤ := eq_top_iff.mpr fun s _ ↦ by
      obtain ⟨t, rfl⟩ := ι.app_surjective V_prod hV_prod_aff s
      have hle : Algebra.adjoin M.OGlob (⋃ j, Set.range fun a ↦
            (Pi.π (orbitK1Target M 𝔫 c₀ (muLine P 𝔫)) j).left.appLE (U_fac j) V_prod
              (Finset.inf_le (f := fun l ↦ (Pi.π (orbitK1Target M 𝔫 c₀ (muLine P 𝔫)) l).left ⁻¹ᵁ U_fac l)
                (Finset.mem_univ j)) a) ≤ S_img.comap ιAlg :=
        Algebra.adjoin_le (by rintro _ ⟨_, ⟨k, rfl⟩, a, rfl⟩; exact hfac_mem k a)
      exact hle (by rw [hV_prod_gen]; trivial)
    intro s; obtain ⟨Q, hQ⟩ : s ∈ S_img := by rw [htop]; trivial
    exact ⟨Q, hQ⟩
  have hpt_inl (a : (ZMod (pPartNorm p 𝔫))ˣ) (τ : HilbertHalfSpace F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
      ((C.point τ).left ≫ (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom) ≫ (C.proj (Sum.inl j)).left =
        (M.X (orbitClass 𝔫 c₀ j.2)).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • τ) := by
    change ((C.point τ).left ≫ (orbitK1ScaleActOver M 𝔫 c₀ a).left) ≫ (C.proj (Sum.inl j)).left = _
    rw [Category.assoc, ← Over.comp_left, orbitK1ScaleActOver_proj_inl,
      ← Over.comp_left, ReducedClosure.point_comp_proj]; rfl
  have hpt_inr (a : (ZMod (pPartNorm p 𝔫))ˣ) (τ : HilbertHalfSpace F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
      (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2)) :
      ((C.point τ).left ≫ (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom) ≫ (C.proj (Sum.inr ⟨j, mkMu t⟩)).left =
        (rmTorsionComplexPt M 𝔫 (orbitClass 𝔫 c₀ j.2)
          (muTorsToTorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2)
            (muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a)) t))
          (orbitElem M 𝔫 c₀ j.1 j.2 • τ)).left := by
    change ((C.point τ).left ≫ (orbitK1ScaleActOver M 𝔫 c₀ a).left) ≫ (C.proj (Sum.inr ⟨j, mkMu t⟩)).left = _
    rw [Category.assoc, ← Over.comp_left, orbitK1ScaleActOver_proj_inr,
      ← Over.comp_left, ReducedClosure.point_comp_proj]
    change (rmTorsionComplexPt M 𝔫 _ (scaleMuLine P p 𝔫 _ a (mkMu t)).1 _).left = _
    rw [scaleMuLine_mk]
  have hW_K1_iff_scale (a : (ZMod (pPartNorm p 𝔫))ˣ) (τ : HilbertHalfSpace F) :
      LandsIn ((C.point τ).left ≫ (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom) W_K1 ↔
        (∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
          LandsIn ((M.X (orbitClass 𝔫 c₀ j.2)).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • τ)) (uab j).W_Uab) ∧
        (∀ (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2)),
          rmLevelThetaCoord (P.t (orbitClass 𝔫 c₀ j.2)) (M.e (orbitClass 𝔫 c₀ j.2)) 1
            (M.r (orbitClass 𝔫 c₀ j.2)) (orbitElem M 𝔫 c₀ j.1 j.2 • τ) (tors j t).s₀
            (rmPeriodMap (orbitElem M 𝔫 c₀ j.1 j.2 • τ)
              ![0, muTorsRep (muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a)) t)]) ≠ 0) := by
    let pt := (C.point τ).left ≫ (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom
    have hlands_iff : LandsIn pt W_K1 ↔ ∀ k, LandsIn (pt ≫ (C.proj k).left) (U_fac k) := by
      refine ⟨fun h k ↦ landsIn_preimage.1 (h.mono (hW_K1_le k)), fun h z _ ↦ ?_⟩
      change ι (pt z) ∈ V_prod; rw [mem_finsetInf_opens_k1]; intro k _
      change (Pi.π (orbitK1Target M 𝔫 c₀ (muLine P 𝔫)) k).left (ι (pt z)) ∈ U_fac k
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]; exact @h k z trivial
    rw [hlands_iff]; constructor
    · intro h
      refine ⟨fun j ↦ ?_, fun j t ↦ ?_⟩
      · have hj := h (Sum.inl j); dsimp only [pt, U_fac] at hj; rwa [hpt_inl a τ j] at hj
      · have ht := h (Sum.inr ⟨j, mkMu t⟩); rw [hpt_inr a τ j t, hU_fac_inr j t] at ht
        exact ((tors j t).hU_tors_iff _ _).mp ht |>.2
    · rintro ⟨huab, htors⟩ (j | ⟨j, ⟨_, ⟨u, rfl⟩⟩⟩)
      · dsimp only [pt, U_fac]; rw [hpt_inl a τ j]; exact huab j
      · change LandsIn (pt ≫ (C.proj (Sum.inr ⟨j, mkMu u⟩)).left) (U_fac (Sum.inr ⟨j, mkMu u⟩))
        rw [hpt_inr a τ j u, hU_fac_inr j u, (tors j u).hU_tors_iff]; exact ⟨huab j, htors j u⟩
  have hW_K1_pt : LandsIn (C.point τ₀).left W_K1 := by
    have hone : (orbitK1ScaleAct M 𝔫 c₀ 1).asIso.hom = 𝟙 _ := by rw [map_one]; rfl
    rw [← Category.comp_id (C.point τ₀).left, ← hone, hW_K1_iff_scale 1 τ₀]
    refine ⟨fun j ↦ (uab j).hW_Uab_pt, fun j t ↦ ?_⟩
    rw [map_one, muTorsAct_eq_of_sub_mem (crtRep_one_sub_mem p 𝔫) t, muTorsAct_one]; exact (tors j t).hs₀_ne
  have hW_K1_pt_scale (a : (ZMod (pPartNorm p 𝔫))ˣ) :
      LandsIn ((C.point τ₀).left ≫ (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom) W_K1 := by
    let f := (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom
    have hdom : IsDominant f := ⟨dense_iff_closure_eq.mpr (by
      have hs : Function.Surjective f := (Scheme.Hom.homeomorph f).surjective
      rw [Set.range_eq_univ.mpr hs, closure_univ])⟩
    intro z _; change ((C.point τ₀).left ≫ f) z ∈ W_K1
    have hz : z = IsLocalRing.closedPoint ℂ := @Subsingleton.elim (PrimeSpectrum ℂ) inferInstance z _
    rw [Scheme.Hom.comp_apply, hz, hτ₀_gen, genericPoint_map_of_isDominant, ← hτ₀_gen]; exact hW_K1_pt trivial
  have hW_K1_nhd (τ : HilbertHalfSpace F) (hlands : LandsIn (C.point τ).left W_K1) :
      ∀ᶠ z in 𝓝 (fun w ↦ (τ w : ℂ)),
        LandsIn (C.point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left W_K1 := by
    have hhol := holomorphicAt_orbitK1Closure_point M 𝔫 c₀ (muLine P 𝔫) (show (fun w ↦ (τ w : ℂ)) ∈ halfSpaceSet F from fun w ↦ (τ w).im_pos)
    have hlands' : LandsIn (C.point (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ))).left W_K1 := by
      simpa only [show (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ from funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos] using hlands
    exact (hhol (isRegularOn_ofSection (0 : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), W_K1))) hlands').1
  have hπ_K1_eval_scale (a : (ZMod (pPartNorm p 𝔫))ˣ) (τ : HilbertHalfSpace F)
      (hlands : LandsIn ((C.point τ).left ≫ (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom) W_K1) (Q) :
      ofSection (π_K1 Q) (.of ℂ) ((C.point τ).left ≫ (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom) =
        MvPolynomial.eval₂ M.ιO (orbitK1GenVal M 𝔫 c₀ uab tors a τ) Q := by
    let pt := (C.point τ).left ≫ (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom
    refine RingHom.congr_fun (MvPolynomial.ringHom_ext (f := (evalAtComplexPoint pt hlands).comp π_K1)
      (g := MvPolynomial.eval₂Hom M.ιO (orbitK1GenVal M 𝔫 c₀ uab tors a τ)) (fun o ↦ ?_) (fun k ↦ ?_)) Q
    · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
      change ofSection ((orbitK1Base M 𝔫 c₀ (muLine P 𝔫)).appLE ⊤ W_K1 (fun _ _ ↦ trivial)
        ((Scheme.ΓSpecIso (.of M.OGlob)).inv o)) (.of ℂ) pt = M.ιO o
      rw [ofSection_appLE (orbitK1Base M 𝔫 c₀ (muLine P 𝔫)) (U := ⊤) (fun _ _ ↦ trivial) _ hlands]
      have hw : pt ≫ orbitK1Base M 𝔫 c₀ (muLine P 𝔫) = Spec.map (CommRingCat.ofHom M.ιO) := by
        change (C.point τ).left ≫ (orbitK1ScaleActOver M 𝔫 c₀ a).left ≫ C.scheme.hom = _
        rw [(orbitK1ScaleActOver M 𝔫 c₀ a).w]; exact (C.point τ).w
      have hsp : Spec.map (CommRingCat.ofHom M.ιO) =
          Spec.map ((Scheme.ΓSpecIso (.of M.OGlob)).hom ≫ CommRingCat.ofHom M.ιO) ≫
            (isAffineOpen_top (Spec (.of M.OGlob))).fromSpec := by
        rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rw [hw, hsp, ofSection_map_fromSpec]; exact congrArg M.ιO ((Scheme.ΓSpecIso (.of M.OGlob)).inv_hom_id_apply o)
    · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      change ofSection (genMap k) (.of ℂ) pt = orbitK1GenVal M 𝔫 c₀ uab tors a τ k
      cases k with
      | ab j g =>
        dsimp only [genMap]; rw [ofSection_appLE _ _ _ hlands, hpt_inl a τ j, (uab j).hπ_Uab_eval _ (((hW_K1_iff_scale a τ).mp hlands).1 j) _]
        simp only [MvPolynomial.eval₂_X, Sum.elim_inl, orbitK1GenVal]
      | abInv j =>
        dsimp only [genMap]; rw [ofSection_appLE _ _ _ hlands, hpt_inl a τ j, (uab j).hπ_Uab_eval _ (((hW_K1_iff_scale a τ).mp hlands).1 j) _]
        simp only [MvPolynomial.eval₂_X, Sum.elim_inr, orbitK1GenVal]
      | tors j t s =>
        dsimp only [genMap]; rw [ofSection_appLE _ _ _ hlands, hpt_inr a τ j t]
        have htl : LandsIn (rmTorsionComplexPt M 𝔫 (orbitClass 𝔫 c₀ j.2)
            (muTorsToTorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2) (muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a)) t))
            (orbitElem M 𝔫 c₀ j.1 j.2 • τ)).left (tors j t).U_tors := by
          rw [← hpt_inr a τ j t]; exact landsIn_preimage.1 (hlands.mono (hW_K1_le_inr j t))
        rw [(tors j t).hπ_tors_eval _ _ htl (((hW_K1_iff_scale a τ).mp hlands).1 j) _]
        simp only [MvPolynomial.eval₂_X, orbitK1GenVal]
  exact ⟨⟨τ₀, hτ₀_gen, uab, tors, W_K1, hW_K1_aff, fun j ↦ hW_K1_le (Sum.inl j), hW_K1_pt,
    hW_K1_pt_scale, hW_K1_iff_scale, hW_K1_nhd, π_K1, hπ_K1_surj,
    fun o ↦ MvPolynomial.eval₂Hom_C _ _ o, hπ_K1_eval_scale⟩⟩

end OrbitK1Chart

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
