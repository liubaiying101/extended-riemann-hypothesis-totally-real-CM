module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticBdryCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrameInput
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitExactK1Input
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalSectionsPullback
import Mathlib.Tactic.Ext

/-!
# Holomorphicity and Equivariance Specifications for `S7DirectRouteCppFrontier`

Establishes all five `holoSpec` fields of `S7DirectRouteCppFrontier` (and packages
`s7DirectRouteCppFrontier_of_oLevel`) from `S7OLevelAnalyticFrameInput D` and
`cuspBdryEquiv_comp_φ_compat` (generic on `D : S7OLevelBoundaryData P L Q`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing Limits MonoidalCategory NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] instAlgebra_O'_extRing instAlgebra_R'_bdryExtRing

section HoloSpec

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Canonical-`φ'` Specialization:** discharges ALL 5 `holoSpec` obligations of
`S7DirectRouteCppFrontier` for any `φ' : R' →+* ℂ` whose restriction to `L.E.O'` satisfies
`F_an.IsCanon`. -/
theorem holoSpec_of_oLevelFrame_canon {p : ℕ} [Fact p.Prime] (hg : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫}
    {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (F_an : S7OLevelAnalyticFrameInput D)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ) (q : ℕ) (r : Fin D.hodge.m) :
    let R' := extRing L.E R
    let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
    let k : ℤ := (2 * (D.toQuotientBoundarySheafData.m * q + r.1) + 1 : ℤ)
    let ψ : NarrowRayClassGroup 𝔫 →* Rˣ :=
      ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))
    let ψ' : NarrowRayClassGroup 𝔫 →* R'ˣ :=
      (Units.map (algebraMap R R').toMonoidHom).comp ψ
    ∀ (s : Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ B.ℰ r, ⊤)),
      2 ≤ 2 * (D.toQuotientBoundarySheafData.m * q + r.1) + 1 →
      (∀ g : NarrowRayClassGroup 𝔫,
        sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow B.ℒ q).obj (B.ρℰ r)) g s =
          B.eR' (ψ' g : R') • s) →
      ∀ (φ' : R' →+* ℂ),
        F_an.IsCanon (φ'.comp (algebraMap L.E.O' R')) →
        ∃ fComp : NarrowClassGroup F → HilbertHalfSpace F → ℂ,
          (∀ c, IsHolomorphic (fComp c)) ∧
          (∀ c, ∀ γ ∈ Gamma P 𝔫 c, slash k γ (fComp c) = fComp c) ∧
          (∀ 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫),
            diamond 𝔫 𝔞 (ofComponents P k 𝔫 fComp) =
              (((Units.map φ'.toMonoidHom).comp ψ' (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂˣ) : ℂ) •
                ofComponents P k 𝔫 fComp) ∧
          qExp P k (ofComponents P k 𝔫 fComp) = QExpansion.map φ' (qExpSecOfFrame F_an R hpos q r s) ∧
          constTermMap P p k 𝔫 (ofComponents P k 𝔫 fComp) =
            φ' ∘ ((cuspBdryEquiv B r
              (fun q' ↦ cuspUnitMulEquiv (fun g ↦ uNormOfFrame F_an R hpos r g ^ q')
                (fun g w hw ↦ by rw [uNormOfFrame_K1 F_an R hpos r g w hw])
                (fun g b hb ↦ by rw [uNormOfFrame_borel F_an R hpos r g b hb]))
              (fun q' ↦ cuspUnitMulEquiv_diamond (fun g ↦ uNormOfFrame F_an R hpos r g ^ q')
                (fun g w hw ↦ by rw [uNormOfFrame_K1 F_an R hpos r g w hw])
                (fun g b hb ↦ by rw [uNormOfFrame_borel F_an R hpos r g b hb])
                (fun 𝔞 g ↦ by rw [uNormOfFrame_dia F_an R hpos r 𝔞 g]))
              (fun q' a ↦ cuspUnitMulEquiv_pointwise (fun g ↦ uNormOfFrame F_an R hpos r g ^ q')
                (fun g w hw ↦ by rw [uNormOfFrame_K1 F_an R hpos r g w hw])
                (fun g b hb ↦ by rw [uNormOfFrame_borel F_an R hpos r g b hb])
                (B.σ_cusp a))
              q).symm
              (((sectionsFunctor ⊤).map
                ((tensorLeft (TauCeti.tensorPow B.ℒ q).obj).map (B.φ r))).hom s)).1 := by
  intro R' B k ψ ψ' s _ ha_eig φ' hφ
  let φO : L.E.O' →+* ℂ := φ'.comp (algebraMap L.E.O' R')
  let : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
  let : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
    Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
  let : Module R' (NarrowClassGroup F → HilbertHalfSpace F → ℂ) := Module.compHom _ φ'
  let anM := anTensorMap F_an R hpos φ' hφ q r
  let qM := qExpTensorMap F_an R q r
  let bM := bdryEvalTensorMap D F_an R hpos q r
  let e := hodgeSectionsPullbackEquiv D R hpos q r
  let t := e.symm s
  have hk_eq : k = (2 * (D.hodge.m * q + r.1) + 1 : ℤ) := rfl
  have hholo : ∀ u, ∀ c, IsHolomorphic (anM u c) := fun u ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul c₀ s₀ =>
      intro c; rw [anTensorMap_tmul]
      exact IsHolomorphic.smul (φ' c₀) (F_an.anO_holo hpos φO hφ q r s₀ c)
    | add x y hx hy => intro c; rw [anM.map_add]; exact IsHolomorphic.add (hx c) (hy c)
  have hgam : ∀ u, ∀ c, ∀ γ ∈ Gamma P 𝔫 c, slash k γ (anM u c) = anM u c := fun u ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul c₀ s₀ =>
      intro c γ hγ; rw [anTensorMap_tmul]
      exact ((slashLinear k γ).map_smul (φ' c₀) _).trans
        (congrArg (φ' c₀ • ·) (hk_eq ▸ F_an.anO_gamma hpos φO hφ q r s₀ c γ hγ))
    | add x y hx hy =>
      intro c γ hγ; rw [anM.map_add]
      exact ((slashLinear k γ).map_add _ _).trans (congrArg₂ (· + ·) (hx c γ hγ) (hy c γ hγ))
  have hmod : ∀ u, ofComponents P k 𝔫 (anM u) ∈ ModularForms k (K1 𝔫) := fun u ↦
    ofComponents_mem_ModularForms P (hgam u) (hholo u) fun c ↦
      koecher_isBigO_slash_of_Gamma hg P (hholo u c) (hgam u c)
  refine ⟨anM t, hholo t, hgam t, fun 𝔞 ↦ ?_, ?_, ?_⟩
  · let T : R' ⊗[L.E.O'] ↑Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) →
        R' ⊗[L.E.O'] ↑Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
      fun u ↦ e.symm (sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow B.ℒ q).obj (B.ρℰ r))
        (rayClassMk (narrowRayModulus 𝔫) 𝔞) (e u))
    have hdia_u : ∀ u, diamond 𝔫 𝔞 (ofComponents P k 𝔫 (anM u)) =
        ofComponents P k 𝔫 (anM (T u)) := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul c₀ s₀ =>
        have hT : T (c₀ ⊗ₜ[L.E.O'] s₀) = c₀ ⊗ₜ[L.E.O']
            sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow Q.ℒ_even q).obj (D.hodge.ρℰ_O r))
              (rayClassMk (narrowRayModulus 𝔫) 𝔞) s₀ := by
          dsimp only [T]
          rw [hodgeSectionsPullbackEquiv_diamond D R hpos q r, e.symm_apply_apply]
        rw [hT, anTensorMap_tmul, anTensorMap_tmul, ofComponents_smul, (diamond 𝔫 𝔞).map_smul,
          hk_eq, F_an.anO_dia, ← ofComponents_smul]
      | add x y hx hy =>
        have hT : T (x + y) = T x + T y := by
          dsimp only [T]; rw [e.map_add, map_add, e.symm.map_add]
        rw [hT, anM.map_add, anM.map_add, ofComponents_add, ofComponents_add,
          (diamond 𝔫 𝔞).map_add, hx, hy]
    have hTt : T t = (ψ' (rayClassMk (narrowRayModulus 𝔫) 𝔞) : R') • t := by
      dsimp only [T, t]
      rw [e.apply_symm_apply, ha_eig, ← hodgeSectionsPullbackEquiv_smul_eR' D R hpos q r,
        e.symm.map_smul]
    rw [hdia_u t, hTt, anM.map_smul]
    exact ofComponents_smul P k 𝔫 _ _
  · have hq_u : ∀ u, qExp P k (ofComponents P k 𝔫 (anM u)) = QExpansion.map φ' (qM u) := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul c₀ s₀ =>
        rw [anTensorMap_tmul, qExpTensorMap_tmul]
        have hmem : ofComponents P k 𝔫 (F_an.anO hpos φO hφ q r s₀) ∈ ModularForms k (K1 𝔫) :=
          ofComponents_mem_ModularForms P
            (fun c γ hγ ↦ hk_eq ▸ F_an.anO_gamma hpos φO hφ q r s₀ c γ hγ)
            (F_an.anO_holo hpos φO hφ q r s₀) fun c ↦
              koecher_isBigO_slash_of_Gamma hg P (F_an.anO_holo hpos φO hφ q r s₀ c)
                (fun γ hγ ↦ hk_eq ▸ F_an.anO_gamma hpos φO hφ q r s₀ c γ hγ)
        rw [ofComponents_smul]
        have hsm' : qExp P k (φ' c₀ • ofComponents P k 𝔫 (F_an.anO hpos φO hφ q r s₀)) =
            φ' c₀ • qExp P k (ofComponents P k 𝔫 (F_an.anO hpos φO hφ q r s₀)) :=
          (qExpLinear P k).map_smul (φ' c₀)
            ⟨ofComponents P k 𝔫 (F_an.anO hpos φO hφ q r s₀), ModularForms_le_holomorphic _ _ hmem⟩
        rw [hsm', hk_eq, F_an.anO_qExp, qExpMap_smul]
        ext <;> simp [φO, R', QExpansion.map]
      | add x y hx hy =>
        rw [anM.map_add, qM.map_add, (QExpansion.map φ').map_add, ofComponents_add]
        exact ((qExpLinear P k).map_add
          ⟨ofComponents P k 𝔫 (anM x), ModularForms_le_holomorphic _ _ (hmod x)⟩
          ⟨ofComponents P k 𝔫 (anM y), ModularForms_le_holomorphic _ _ (hmod y)⟩).trans
          (congrArg₂ (· + ·) hx hy)
    exact hq_u t
  · have hc_u : ∀ u, constTermMap P p k 𝔫 (ofComponents P k 𝔫 (anM u)) = φ' ∘ (bM u).1 := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul c₀ s₀ =>
        rw [anTensorMap_tmul, bdryEvalTensorMap_tmul]
        have hmem : ofComponents P k 𝔫 (F_an.anO hpos φO hφ q r s₀) ∈ ModularForms k (K1 𝔫) :=
          ofComponents_mem_ModularForms P
            (fun c γ hγ ↦ hk_eq ▸ F_an.anO_gamma hpos φO hφ q r s₀ c γ hγ)
            (F_an.anO_holo hpos φO hφ q r s₀) fun c ↦
              koecher_isBigO_slash_of_Gamma hg P (F_an.anO_holo hpos φO hφ q r s₀ c)
                (fun γ hγ ↦ hk_eq ▸ F_an.anO_gamma hpos φO hφ q r s₀ c γ hγ)
        rw [ofComponents_smul, constTermMap_smul P p k 𝔫 (φ' c₀) hmem, hk_eq, F_an.anO_constTerm]
        funext g; simp [φO, R', C_pkSpace_mapRingHom]
      | add x y hx hy =>
        rw [anM.map_add, bM.map_add, ofComponents_add,
          constTermMap_add P p k 𝔫 (hmod x) (hmod y), hx, hy]
        funext g; simp
    have he_s : e t = s := e.apply_symm_apply s
    refine (hc_u t).trans (congrArg (φ' ∘ ·) (Eq.symm ?_))
    conv_lhs => rw [← he_s]
    let φ_hom := (((sectionsFunctor ⊤).map
      ((tensorLeft (TauCeti.tensorPow B.ℒ q).obj).map (B.φ r))).hom)
    refine cuspBdryEquiv_tmul_induction B r _ _ _ q
      e (fun x y ↦ e.map_add x y) φ_hom (fun x y ↦ φ_hom.map_add (e x) (e y))
      bM (fun c₀ s₀ ↦ ?_) t
    let w : C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R' :=
      cuspPointwiseAct (2 * r.1 + 1 : ℤ) (B.σ_cusp ((bdryTrivUnit D R hpos F_an.htrivO).1 ^ q))
        (c₀ • C_pkSpace_mapRingHom (2 * r.1 + 1 : ℤ) (algebraMap L.E.O' R')
          (bdryEvalO D hpos F_an.htrivO q r s₀))
    have hcompat := cuspBdryEquiv_comp_φ_compat D R hpos F_an.htrivO q r c₀ s₀
    refine (cuspBdryEquiv_symm_eq_uScale_symm B r _ _ _ q
      (φ_hom (e (c₀ ⊗ₜ[L.E.O'] s₀))) w hcompat).trans ?_
    refine (uScaleFrame_symm_pointwise D F_an R hpos q r _ _ _).trans ?_
    exact (congrArg Subtype.val (bdryEvalTensorMap_tmul D F_an R hpos q r c₀ s₀)).symm

/-- **Main B3 Theorem (C1 / R-a):** upgrades `holoSpec_of_oLevelFrame_canon` from canonical
`φO` to **ALL** complex embeddings `φ' : extRing L.E R →+* ℂ` via `S7AutCTransportInput`
(A1 `exists_complexAut_extend`, A2 `exists_autC_form`, A3 `constTermMap_autC`). -/
theorem holoSpec_of_oLevelFrame {p : ℕ} [Fact p.Prime] (hg : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫}
    {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (F_an : S7OLevelAnalyticFrameInput D)
    (T : S7AutCTransportInput p F P 𝔫)
    (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ) (q : ℕ) (r : Fin D.hodge.m) :
    let R' := extRing L.E R
    let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
    let k : ℤ := (2 * (D.toQuotientBoundarySheafData.m * q + r.1) + 1 : ℤ)
    let ψ : NarrowRayClassGroup 𝔫 →* Rˣ :=
      ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))
    let ψ' : NarrowRayClassGroup 𝔫 →* R'ˣ :=
      (Units.map (algebraMap R R').toMonoidHom).comp ψ
    ∀ (s : Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ B.ℰ r, ⊤)),
      2 ≤ 2 * (D.toQuotientBoundarySheafData.m * q + r.1) + 1 →
      (∀ g : NarrowRayClassGroup 𝔫,
        sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow B.ℒ q).obj (B.ρℰ r)) g s =
          B.eR' (ψ' g : R') • s) →
      ∀ (φ' : R' →+* ℂ),
        ∃ fComp : NarrowClassGroup F → HilbertHalfSpace F → ℂ,
          (∀ c, IsHolomorphic (fComp c)) ∧
          (∀ c, ∀ γ ∈ Gamma P 𝔫 c, slash k γ (fComp c) = fComp c) ∧
          (∀ 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫),
            diamond 𝔫 𝔞 (ofComponents P k 𝔫 fComp) =
              (((Units.map φ'.toMonoidHom).comp ψ' (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂˣ) : ℂ) •
                ofComponents P k 𝔫 fComp) ∧
          qExp P k (ofComponents P k 𝔫 fComp) = QExpansion.map φ' (qExpSecOfFrame F_an R hpos q r s) ∧
          constTermMap P p k 𝔫 (ofComponents P k 𝔫 fComp) =
            φ' ∘ ((cuspBdryEquiv B r
              (fun q' ↦ cuspUnitMulEquiv (fun g ↦ uNormOfFrame F_an R hpos r g ^ q')
                (fun g w hw ↦ by rw [uNormOfFrame_K1 F_an R hpos r g w hw])
                (fun g b hb ↦ by rw [uNormOfFrame_borel F_an R hpos r g b hb]))
              (fun q' ↦ cuspUnitMulEquiv_diamond (fun g ↦ uNormOfFrame F_an R hpos r g ^ q')
                (fun g w hw ↦ by rw [uNormOfFrame_K1 F_an R hpos r g w hw])
                (fun g b hb ↦ by rw [uNormOfFrame_borel F_an R hpos r g b hb])
                (fun 𝔞 g ↦ by rw [uNormOfFrame_dia F_an R hpos r 𝔞 g]))
              (fun q' a ↦ cuspUnitMulEquiv_pointwise (fun g ↦ uNormOfFrame F_an R hpos r g ^ q')
                (fun g w hw ↦ by rw [uNormOfFrame_K1 F_an R hpos r g w hw])
                (fun g b hb ↦ by rw [uNormOfFrame_borel F_an R hpos r g b hb])
                (B.σ_cusp a))
              q).symm
              (((sectionsFunctor ⊤).map
                ((tensorLeft (TauCeti.tensorPow B.ℒ q).obj).map (B.φ r))).hom s)).1 := by
  intro R' B k ψ ψ' s hk2 ha_eig φ'
  obtain ⟨τ, hτ_canon⟩ :=
    F_an.hcanon_aut T.exists_complexAut_extend (φ'.comp (algebraMap L.E.O' R'))
  let φ'_c : R' →+* ℂ := τ.symm.toRingHom.comp φ'
  have hφ'_c : F_an.IsCanon (φ'_c.comp (algebraMap L.E.O' R')) := by
    simpa only [φ'_c, RingHom.comp_assoc] using hτ_canon
  obtain ⟨fComp₀, hholo₀, hgam₀, hdia₀, hq₀, hconst₀⟩ :=
    holoSpec_of_oLevelFrame_canon hg P D F_an R hpos ψ₀ q r s hk2 ha_eig φ'_c hφ'_c
  let f₀ : AdelicFn F := ofComponents P k 𝔫 fComp₀
  have hf₀_mod : f₀ ∈ ModularForms k (K1 𝔫) :=
    ofComponents_mem_ModularForms P hgam₀ hholo₀ fun c ↦
      koecher_isBigO_slash_of_Gamma hg P (hholo₀ c) (hgam₀ c)
  have hf₀_char : f₀ ∈ ModularFormsChar k 𝔫 ((Units.map φ'_c.toMonoidHom).comp ψ') := by
    refine Submodule.mem_inf.mpr ⟨hf₀_mod, ?_⟩
    rw [Submodule.mem_iInf]
    intro 𝔞
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
    exact hdia₀ 𝔞
  have hk2_int : (2 : ℤ) ≤ k := by dsimp only [k]; omega
  have hk3_int : (3 : ℤ) ≤ k := by dsimp only [k]; omega
  have hk_odd : Odd k := ⟨(D.toQuotientBoundarySheafData.m * q + r.1 : ℤ), rfl⟩
  obtain ⟨fτ, hfτ_char, hfτ_q⟩ := T.exists_autC_form τ hk2_int hf₀_char
  have hχ_eq : (Units.map τ.toMonoidHom).comp ((Units.map φ'_c.toMonoidHom).comp ψ') =
      (Units.map φ'.toMonoidHom).comp ψ' := by
    ext g; simp [φ'_c]
  rw [hχ_eq] at hfτ_char
  have hfτ_mod : fτ ∈ ModularForms k (K1 𝔫) := ModularFormsChar_le k 𝔫 _ hfτ_char
  have hcomp_eq : ofComponents P k 𝔫 (fun c ↦ component P c fτ) = fτ :=
    ofComponents_component P hfτ_mod
  refine ⟨fun c ↦ component P c fτ,
    fun c ↦ ModularForms_le_holomorphic k (K1 𝔫) hfτ_mod (componentRep P c),
    fun c γ hγ ↦ component_slash_eq P hfτ_mod hγ,
    fun 𝔞 ↦ ?_, ?_, ?_⟩
  · rw [hcomp_eq]
    have hmem := (Submodule.mem_iInf _).mp (Submodule.mem_inf.mp hfτ_char).2 𝔞
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] using hmem
  · rw [hcomp_eq, hfτ_q, hq₀]
    ext <;> simp [φ'_c, QExpansion.map]
  · rw [hcomp_eq]
    let ψ₀_c : NarrowRayClassGroup (pPartIdeal p 𝔫) →* ℂˣ :=
      (Units.map (φ'_c.comp (algebraMap R R')).toMonoidHom).comp ψ₀
    have hψ₀_eq : ψ₀_c.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫)) =
        (Units.map φ'_c.toMonoidHom).comp ψ' := by
      ext g; simp [ψ₀_c, ψ', ψ]
    have hf₀_char' : f₀ ∈ ModularFormsChar k 𝔫
        (ψ₀_c.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))) :=
      hψ₀_eq ▸ hf₀_char
    have hct := T.constTermMap_autC hsqf τ hk3_int hk_odd ψ₀_c hf₀_char' hfτ_mod hfτ_q
    rw [hct, hconst₀]
    funext g
    exact τ.apply_symm_apply _

end HoloSpec

end Lib.HilbertModularForms.Silliman.ConstTerm
