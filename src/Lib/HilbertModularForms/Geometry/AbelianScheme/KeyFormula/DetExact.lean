module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DetExactAux
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.FiberIso
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Mul
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Stalk
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
public import TauCeti.LinearAlgebra.ExteriorPower.FreeShortExact
import Mathlib.Tactic.Ext

/-!
# Multiplicativity of Determinant on Short Exact Sequences

Proves `det_shortExact_iso` and `det_shortExact`: for a short exact sequence
`0 → K → E → Q → 0` of finite locally free sheaves of constant ranks `n`, `n + r`, `r` on a
scheme `S`, `(det K).obj ⊗ (det Q).obj ≅ (det E).obj` and `det E = det K * det Q` in
`LineBundleClass S`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TopCat.Presheaf TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- Underlying sheaf of `det E` is `⋀^n E` when `E` has constant rank `n`. -/
def det_obj_iso_exteriorPower {S : Scheme.{0}} (E : FiniteLocallyFreeSheaf S)
    {n : ℕ} (hE : ∀ x : S, E.rank x = n) :
    (FiniteLocallyFreeSheaf.det E).obj ≅ (SheafOfModules.exteriorPower S.sheaf n).obj E.obj := by
  let En : FiniteLocallyFreeSheaf.FixedRank S n :=
    ⟨E, (FiniteLocallyFreeSheaf.isConstantRank_iff E n).mpr hE⟩
  exact (SheafOfModules.isInvertible S).ι.mapIso (FiniteLocallyFreeSheaf.detIsoDeterminant En) ≪≫
    eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj En)

/-- Naturality of `TauCeti.SheafOfModules.tensorStalkEquivMonoidal` under `f ⊗ₘ g`. -/
theorem tensorStalkEquivMonoidal_naturality {S : Scheme.{0}}
    {M₁ M₂ N₁ N₂ : SheafOfModules (SheafOfModules.ringCatSheaf S.sheaf)}
    (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) (x : S)
    (t : ↑(stalk (M₁ ⊗ N₁).val.presheaf x)) :
    TauCeti.SheafOfModules.tensorStalkEquivMonoidal S.sheaf M₂ N₂ x
      (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x (f ⊗ₘ g).val t) =
    TensorProduct.map
      (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x f.val)
      (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x g.val)
      (TauCeti.SheafOfModules.tensorStalkEquivMonoidal S.sheaf M₁ N₁ x t) := by
  let e₁ := TauCeti.SheafOfModules.tensorStalkEquivMonoidal S.sheaf M₁ N₁ x
  let e₂ := TauCeti.SheafOfModules.tensorStalkEquivMonoidal S.sheaf M₂ N₂ x
  rw [← e₁.symm_apply_apply t]
  generalize e₁ t = u
  induction u using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, map_add, map_add, ha, hb]
    exact (map_add _ _ _).symm.trans (congrArg _ (map_add _ _ _).symm)
  | tmul a b =>
    obtain ⟨U, hxU, s₁, rfl⟩ := TopCat.Presheaf.exists_germ_eq M₁.val.presheaf a
    obtain ⟨V, hxV, s₂, rfl⟩ := TopCat.Presheaf.exists_germ_eq N₁.val.presheaf b
    let W := U ⊓ V
    have hxW : x ∈ W := ⟨hxU, hxV⟩
    let s₁' : M₁.val.obj (op W) := M₁.val.map (homOfLE (inf_le_left (a := U) (b := V))).op s₁
    let s₂' : N₁.val.obj (op W) := N₁.val.map (homOfLE (inf_le_right (a := U) (b := V))).op s₂
    have hs₁ : TopCat.Presheaf.germ M₁.val.presheaf U x hxU s₁ =
        TopCat.Presheaf.germ M₁.val.presheaf W x hxW s₁' :=
      (TopCat.Presheaf.germ_res_apply M₁.val.presheaf (homOfLE (inf_le_left (a := U) (b := V))) x hxW s₁).symm
    have hs₂ : TopCat.Presheaf.germ N₁.val.presheaf V x hxV s₂ =
        TopCat.Presheaf.germ N₁.val.presheaf W x hxW s₂' :=
      (TopCat.Presheaf.germ_res_apply N₁.val.presheaf (homOfLE (inf_le_right (a := U) (b := V))) x hxW s₂).symm
    rw [hs₁, hs₂]
    have hL : e₂ (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x (f ⊗ₘ g).val
        (e₁.symm (TopCat.Presheaf.germ M₁.val.presheaf W x hxW s₁' ⊗ₜ[↑(stalk S.sheaf.obj x)]
          TopCat.Presheaf.germ N₁.val.presheaf W x hxW s₂'))) =
        TopCat.Presheaf.germ M₂.val.presheaf W x hxW (f.val.app (op W) s₁') ⊗ₜ[↑(stalk S.sheaf.obj x)]
          TopCat.Presheaf.germ N₂.val.presheaf W x hxW (g.val.app (op W) s₂') := by
      rw [show e₁.symm (TopCat.Presheaf.germ M₁.val.presheaf W x hxW s₁' ⊗ₜ[↑(stalk S.sheaf.obj x)]
            TopCat.Presheaf.germ N₁.val.presheaf W x hxW s₂') =
          TopCat.Presheaf.germ (M₁ ⊗ N₁).val.presheaf W x hxW
            ((Functor.LaxMonoidal.μ (SheafOfModules.forget (SheafOfModules.ringCatSheaf S.sheaf)) M₁ N₁).app
              (op W) (s₁' ⊗ₜ[S.sheaf.obj.obj (op W)] s₂')) from
          TauCeti.SheafOfModules.tensorStalkEquivMonoidal_symm_tmul_germ S.sheaf M₁ N₁ x W hxW s₁' s₂']
      refine (congrArg e₂ (PresheafOfModules.stalkMapCommRing_germ (S := S.sheaf.obj) x
        (f ⊗ₘ g).val W hxW _)).trans ?_
      have hnat := Functor.LaxMonoidal.μ_natural
        (SheafOfModules.forget (SheafOfModules.ringCatSheaf S.sheaf)) f g
      have hnatW := congrArg (fun k ↦ k.app (op W) (s₁' ⊗ₜ[S.sheaf.obj.obj (op W)] s₂')) hnat
      dsimp only [PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at hnatW
      rw [show (f ⊗ₘ g).val.app (op W)
          ((Functor.LaxMonoidal.μ (SheafOfModules.forget (SheafOfModules.ringCatSheaf S.sheaf)) M₁ N₁).app
            (op W) (s₁' ⊗ₜ[S.sheaf.obj.obj (op W)] s₂')) =
          (Functor.LaxMonoidal.μ (SheafOfModules.forget (SheafOfModules.ringCatSheaf S.sheaf)) M₂ N₂).app
            (op W) (f.val.app (op W) s₁' ⊗ₜ[S.sheaf.obj.obj (op W)] g.val.app (op W) s₂') from hnatW.symm]
      exact TauCeti.SheafOfModules.tensorStalkEquivMonoidal_germ S.sheaf M₂ N₂ x W hxW _ _
    have hR : TensorProduct.map (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x f.val)
        (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x g.val)
        (e₁ (e₁.symm (TopCat.Presheaf.germ M₁.val.presheaf W x hxW s₁' ⊗ₜ[↑(stalk S.sheaf.obj x)]
          TopCat.Presheaf.germ N₁.val.presheaf W x hxW s₂'))) =
        TopCat.Presheaf.germ M₂.val.presheaf W x hxW (f.val.app (op W) s₁') ⊗ₜ[↑(stalk S.sheaf.obj x)]
          TopCat.Presheaf.germ N₂.val.presheaf W x hxW (g.val.app (op W) s₂') :=
      (congrArg _ (e₁.apply_symm_apply _)).trans <|
        (TensorProduct.map_tmul _ _ _ _).trans <|
        congrArg₂ (TensorProduct.tmul _)
          (PresheafOfModules.stalkMapCommRing_germ (S := S.sheaf.obj) x f.val W hxW s₁')
          (PresheafOfModules.stalkMapCommRing_germ (S := S.sheaf.obj) x g.val W hxW s₂')
    exact hL.trans hR.symm

/-- **Determinant of a short exact sequence (canonical isomorphism):**
for a short exact sequence `0 → K → E → Q → 0` of finite locally free sheaves of constant ranks
`n`, `n + r`, `r` on `S`, `(det K).obj ⊗ (det Q).obj ≅ (det E).obj`. -/
def det_shortExact_iso {S : Scheme.{0}} (K E Q : FiniteLocallyFreeSheaf S)
    {n r : ℕ} (hK : ∀ x : S, K.rank x = n) (hQ : ∀ x : S, Q.rank x = r)
    (hE : ∀ x : S, E.rank x = n + r)
    {f : K.obj ⟶ E.obj} {q : E.obj ⟶ Q.obj} {w : f ≫ q = 0}
    (hS : (ShortComplex.mk f q w).ShortExact) :
    (FiniteLocallyFreeSheaf.det K).obj ⊗ (FiniteLocallyFreeSheaf.det Q).obj ≅
      (FiniteLocallyFreeSheaf.det E).obj := by
  let K_sh : SheafOfModules (SheafOfModules.ringCatSheaf S.sheaf) := K.obj
  let E_sh : SheafOfModules (SheafOfModules.ringCatSheaf S.sheaf) := E.obj
  let Q_sh : SheafOfModules (SheafOfModules.ringCatSheaf S.sheaf) := Q.obj
  let f_sh : K_sh ⟶ E_sh := f
  let q_sh : E_sh ⟶ Q_sh := q
  let extK := (SheafOfModules.exteriorPower S.sheaf n).obj K_sh
  let extE := (SheafOfModules.exteriorPower S.sheaf r).obj E_sh
  let extQ := (SheafOfModules.exteriorPower S.sheaf r).obj Q_sh
  let extE_nr := (SheafOfModules.exteriorPower S.sheaf (n + r)).obj E_sh
  let π : extK ⊗ extE ⟶ extK ⊗ extQ :=
    𝟙 extK ⊗ₘ (SheafOfModules.exteriorPower S.sheaf r).map q_sh
  let ψ : extK ⊗ extE ⟶ extE_nr :=
    ((SheafOfModules.exteriorPower S.sheaf n).map f_sh ▷ extE) ≫
      SheafOfModules.exteriorPowerMul E_sh n r
  have hstalk_fac (x : S) :
      let R_x := ↑(stalk S.sheaf.obj x)
      ∃ e_x : ↑(stalk (extK ⊗ extQ).val.presheaf x) ≃ₗ[R_x] ↑(stalk extE_nr.val.presheaf x),
        Function.Surjective (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x π.val) ∧
        ∀ t, PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x ψ.val t =
          e_x (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x π.val t) := by
    intro R_x
    let eK := K_sh.exteriorPowerStalkEquiv (R := S.sheaf) x n
    let eE := E_sh.exteriorPowerStalkEquiv (R := S.sheaf) x r
    let eQ := Q_sh.exteriorPowerStalkEquiv (R := S.sheaf) x r
    let eEnr := E_sh.exteriorPowerStalkEquiv (R := S.sheaf) x (n + r)
    let eKQ := TauCeti.SheafOfModules.tensorStalkEquivMonoidal S.sheaf extK extQ x
    let eKE := TauCeti.SheafOfModules.tensorStalkEquivMonoidal S.sheaf extK extE x
    obtain ⟨hf_x0, he_x0, hq_x0⟩ := stalk_shortExact_of_shortExact hS x
    have hf_x : Function.Injective (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x f_sh.val) := hf_x0
    have he_x : Function.Exact (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x f_sh.val)
        (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x q_sh.val) := he_x0
    have hq_x : Function.Surjective (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x q_sh.val) := hq_x0
    have : Nontrivial R_x := inferInstanceAs (Nontrivial (S.presheaf.stalk x))
    have : Module.Free R_x ↑(stalk K_sh.val.presheaf x) := K.free_stalk x
    have : Module.Finite R_x ↑(stalk K_sh.val.presheaf x) := K.finite_stalk x
    have : Module.Free R_x ↑(stalk Q_sh.val.presheaf x) := Q.free_stalk x
    have : Module.Finite R_x ↑(stalk Q_sh.val.presheaf x) := Q.finite_stalk x
    let bK := Module.Free.chooseBasis R_x ↑(stalk K_sh.val.presheaf x)
    let bQ := Module.Free.chooseBasis R_x ↑(stalk Q_sh.val.presheaf x)
    have hKfin : Module.finrank R_x ↑(stalk K_sh.val.presheaf x) = n :=
      (FiniteLocallyFreeSheaf.finrank_stalk K x).trans (hK x)
    have hQfin : Module.finrank R_x ↑(stalk Q_sh.val.presheaf x) = r :=
      (FiniteLocallyFreeSheaf.finrank_stalk Q x).trans (hQ x)
    let bK' : Module.Basis (Fin n) R_x ↑(stalk K_sh.val.presheaf x) :=
      bK.reindex (Fintype.equivOfCardEq (by
        rw [Fintype.card_fin, ← Module.finrank_eq_card_chooseBasisIndex, hKfin]))
    let bQ' : Module.Basis (Fin r) R_x ↑(stalk Q_sh.val.presheaf x) :=
      bQ.reindex (Fintype.equivOfCardEq (by
        rw [Fintype.card_fin, ← Module.finrank_eq_card_chooseBasisIndex, hQfin]))
    let se := TauCeti.exteriorPower.shortExactEquivOfBasis hf_x he_x hq_x bK' bQ'
    let e_x : ↑(stalk (extK ⊗ extQ).val.presheaf x) ≃ₗ[R_x] ↑(stalk extE_nr.val.presheaf x) :=
      eKQ ≪≫ₗ (TensorProduct.congr eK eQ) ≪≫ₗ se ≪≫ₗ eEnr.symm
    have hπ_nat (t : ↑(stalk (extK ⊗ extE).val.presheaf x)) :
        (TensorProduct.congr eK eQ) (eKQ (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x π.val t)) =
        TensorProduct.map LinearMap.id
          (exteriorPower.map r (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x q_sh.val))
          ((TensorProduct.congr eK eE) (eKE t)) := by
      have h1 := tensorStalkEquivMonoidal_naturality
        (𝟙 extK) ((SheafOfModules.exteriorPower S.sheaf r).map q_sh) x t
      have h2 := E_sh.exteriorPowerStalkEquiv_naturality (R := S.sheaf) x r q_sh
      change (TensorProduct.congr eK eQ)
        (TauCeti.SheafOfModules.tensorStalkEquivMonoidal S.sheaf extK extQ x
          (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x π.val t)) = _
      rw [h1]
      generalize eKE t = u
      induction u using TensorProduct.inductionOn with
      | add a b ha hb =>
        exact (congrArg (TensorProduct.congr eK eQ) (map_add _ a b)).trans <|
          (map_add (TensorProduct.congr eK eQ) _ _).trans <|
          (congrArg₂ (· + ·) ha hb).trans <|
          (map_add _ _ _).symm.trans (congrArg _ (map_add _ a b).symm)
      | tmul a b =>
        have htm := TensorProduct.map_tmul
          (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x (𝟙 extK.val))
          (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x
            ((SheafOfModules.exteriorPower S.sheaf r).map q_sh).val) a b
        have ha1 : eK (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x (𝟙 extK.val) a) =
            eK a :=
          congrArg eK (LinearMap.congr_fun
            (PresheafOfModules.stalkMapCommRing_id (S := S.sheaf.obj) (N := extK.val) x) a)
        exact (congrArg (TensorProduct.congr eK eQ) htm).trans <|
          (TensorProduct.congr_tmul eK eQ _ _).trans <|
          (congrArg₂ (TensorProduct.tmul R_x) ha1 (LinearMap.congr_fun h2 b)).trans <|
          (TensorProduct.map_tmul LinearMap.id
            (exteriorPower.map r (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x q_sh.val))
            (eK a) (eE b)).symm.trans <|
          congrArg _ (TensorProduct.congr_tmul eK eE a b).symm
    have hπ_surj : Function.Surjective
        (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x π.val) := by
      have hqr : Function.Surjective
          (exteriorPower.map r (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x q_sh.val)) :=
        exteriorPower.map_surjective (n := r) hq_x
      have htm : Function.Surjective (TensorProduct.map (LinearMap.id (R := R_x)
          (M := ⋀[R_x]^n ↑(stalk K_sh.val.presheaf x)))
          (exteriorPower.map r (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x q_sh.val))) :=
        TensorProduct.map_surjective Function.surjective_id hqr
      intro y
      obtain ⟨z, hz⟩ := htm ((TensorProduct.congr eK eQ) (eKQ y))
      refine ⟨eKE.symm ((TensorProduct.congr eK eE).symm z), ?_⟩
      apply eKQ.injective; apply (TensorProduct.congr eK eQ).injective
      have h1 := hπ_nat (eKE.symm ((TensorProduct.congr eK eE).symm z))
      rw [eKE.apply_symm_apply] at h1
      rw [show (TensorProduct.congr eK eE) ((TensorProduct.congr eK eE).symm z) = z from
        (TensorProduct.congr eK eE).apply_symm_apply z] at h1
      exact h1.trans hz
    refine ⟨e_x, hπ_surj, ?_⟩
    have hcomp_eq :
        (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x ψ.val).comp
          (eKE.symm.toLinearMap.comp (TensorProduct.congr eK eE).symm.toLinearMap) =
        (e_x.toLinearMap.comp (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x π.val)).comp
          (eKE.symm.toLinearMap.comp (TensorProduct.congr eK eE).symm.toLinearMap) := by
      apply TensorProduct.ext
      refine LinearMap.ext_on_range (exteriorPower.ιMulti_span R_x n _) fun v ↦
        LinearMap.ext_on_range (exteriorPower.ιMulti_span R_x r _) fun z ↦ ?_
      change PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x ψ.val
          (eKE.symm (eK.symm (exteriorPower.ιMulti R_x n v) ⊗ₜ[R_x]
            eE.symm (exteriorPower.ιMulti R_x r z))) =
        e_x (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x π.val
          (eKE.symm (eK.symm (exteriorPower.ιMulti R_x n v) ⊗ₜ[R_x]
            eE.symm (exteriorPower.ιMulti R_x r z))))
      apply eEnr.injective
      have hLHS : eEnr (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x ψ.val
          (eKE.symm (eK.symm (exteriorPower.ιMulti R_x n v) ⊗ₜ[R_x]
            eE.symm (exteriorPower.ιMulti R_x r z)))) =
          exteriorPower.ιMulti R_x (n + r)
            (Fin.append (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x f_sh.val ∘ v) z) := by
        change eEnr (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x
            (((SheafOfModules.exteriorPower S.sheaf n).map f_sh ▷ extE).val ≫
              (SheafOfModules.exteriorPowerMul E_sh n r).val) _) = _
        rw [PresheafOfModules.stalkMapCommRing_comp, LinearMap.comp_apply]
        have hwf := tensorStalkEquivMonoidal_naturality
          ((SheafOfModules.exteriorPower S.sheaf n).map f_sh) (𝟙 extE) x
          (eKE.symm (eK.symm (exteriorPower.ιMulti R_x n v) ⊗ₜ[R_x]
            eE.symm (exteriorPower.ιMulti R_x r z)))
        have hfn := LinearMap.congr_fun
          (K_sh.exteriorPowerStalkEquiv_naturality (R := S.sheaf) x n f_sh)
          (eK.symm (exteriorPower.ιMulti R_x n v))
        have hfn' : PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x
            ((SheafOfModules.exteriorPower S.sheaf n).map f_sh).val
            (eK.symm (exteriorPower.ιMulti R_x n v)) =
            (E_sh.exteriorPowerStalkEquiv (R := S.sheaf) x n).symm
              (exteriorPower.ιMulti R_x n
                (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x f_sh.val ∘ v)) := by
          apply (E_sh.exteriorPowerStalkEquiv (R := S.sheaf) x n).injective
          rw [LinearEquiv.apply_symm_apply]
          change (E_sh.exteriorPowerStalkEquiv (R := S.sheaf) x n)
            (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x
              ((SheafOfModules.exteriorPower S.sheaf n).map f_sh).val
              (eK.symm (exteriorPower.ιMulti R_x n v))) =
            exteriorPower.map n (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x f_sh.val)
              (eK (eK.symm (exteriorPower.ιMulti R_x n v))) at hfn
          rw [eK.apply_symm_apply] at hfn
          exact hfn.trans (exteriorPower.map_apply_ιMulti
            (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x f_sh.val) v)
        have hwk : PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x
            (((SheafOfModules.exteriorPower S.sheaf n).map f_sh ▷ extE)).val
            (eKE.symm (eK.symm (exteriorPower.ιMulti R_x n v) ⊗ₜ[R_x]
              eE.symm (exteriorPower.ιMulti R_x r z))) =
            (TauCeti.SheafOfModules.tensorStalkEquivMonoidal S.sheaf
              ((SheafOfModules.exteriorPower S.sheaf n).obj E_sh) extE x).symm
              ((E_sh.exteriorPowerStalkEquiv (R := S.sheaf) x n).symm
                (exteriorPower.ιMulti R_x n
                  (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x f_sh.val ∘ v)) ⊗ₜ[R_x]
                eE.symm (exteriorPower.ιMulti R_x r z)) := by
          apply (TauCeti.SheafOfModules.tensorStalkEquivMonoidal S.sheaf _ extE x).injective
          rw [LinearEquiv.apply_symm_apply]
          rw [MonoidalCategory.tensorHom_id] at hwf
          refine hwf.trans ?_
          refine (congrArg _ (eKE.apply_symm_apply _)).trans ?_
          refine (TensorProduct.map_tmul _ _ _ _).trans ?_
          exact congrArg₂ (TensorProduct.tmul R_x) hfn'
            (LinearMap.congr_fun
              (PresheafOfModules.stalkMapCommRing_id (S := S.sheaf.obj) (N := extE.val) x) _)
        rw [hwk]
        exact exteriorPowerMul_stalk_ιMulti E_sh x n r _ z
      have hRHS : eEnr (e_x (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x π.val
          (eKE.symm (eK.symm (exteriorPower.ιMulti R_x n v) ⊗ₜ[R_x]
            eE.symm (exteriorPower.ιMulti R_x r z))))) =
          exteriorPower.ιMulti R_x (n + r)
            (Fin.append (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x f_sh.val ∘ v) z) := by
        have hp := hπ_nat
          (eKE.symm (eK.symm (exteriorPower.ιMulti R_x n v) ⊗ₜ[R_x]
            eE.symm (exteriorPower.ιMulti R_x r z)))
        have hp' : (TensorProduct.congr eK eQ)
            (eKQ (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x π.val
              (eKE.symm (eK.symm (exteriorPower.ιMulti R_x n v) ⊗ₜ[R_x]
                eE.symm (exteriorPower.ιMulti R_x r z))))) =
            exteriorPower.ιMulti R_x n v ⊗ₜ[R_x]
              exteriorPower.ιMulti R_x r
                (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x q_sh.val ∘ z) := by
          refine hp.trans ?_
          refine (congrArg _ ((congrArg (TensorProduct.congr eK eE) (eKE.apply_symm_apply _)).trans
            ((TensorProduct.congr_tmul eK eE _ _).trans
              (congrArg₂ (TensorProduct.tmul R_x) (eK.apply_symm_apply _)
                (eE.apply_symm_apply _))))).trans ?_
          exact (TensorProduct.map_tmul _ _ _ _).trans
            (congrArg₂ (TensorProduct.tmul R_x) rfl
              (exteriorPower.map_apply_ιMulti
                (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x q_sh.val) z))
        exact (eEnr.apply_symm_apply _).trans <|
          (congrArg se hp').trans <|
          TauCeti.exteriorPower.shortExactEquivOfBasis_tmul_ιMulti hf_x he_x hq_x bK' bQ' v z
      exact hLHS.trans hRHS.symm
    intro t
    have ht := LinearMap.congr_fun hcomp_eq ((TensorProduct.congr eK eE) (eKE t))
    change PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x ψ.val
        (eKE.symm ((TensorProduct.congr eK eE).symm ((TensorProduct.congr eK eE) (eKE t)))) =
      e_x (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x π.val
        (eKE.symm ((TensorProduct.congr eK eE).symm ((TensorProduct.congr eK eE) (eKE t))))) at ht
    rwa [(TensorProduct.congr eK eE).symm_apply_apply, eKE.symm_apply_apply] at ht
  have : Epi π := epi_of_forall_surjective_stalkMapCommRing π fun x ↦ (hstalk_fac x).choose_spec.1
  have hker : kernel.ι π ≫ ψ = 0 := by
    refine hom_eq_zero_of_stalkMapCommRing_eq_zero _ fun x ↦ ?_
    obtain ⟨e_x, -, hfac⟩ := hstalk_fac x
    change PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x ((kernel.ι π).val ≫ ψ.val) = 0
    rw [PresheafOfModules.stalkMapCommRing_comp]
    ext t
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [hfac]
    have h0 : PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x π.val
        (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x (kernel.ι π).val t) = 0 := by
      have hc := LinearMap.congr_fun
        (PresheafOfModules.stalkMapCommRing_comp (S := S.sheaf.obj) x (kernel.ι π).val π.val) t
      dsimp only [LinearMap.comp_apply] at hc
      rw [← hc]
      change PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x (kernel.ι π ≫ π).val t = 0
      rw [kernel.condition]
      exact LinearMap.congr_fun (stalkMapCommRing_zero x) t
    rw [h0, map_zero]
  let Φ : extK ⊗ extQ ⟶ extE_nr := Abelian.epiDesc π ψ hker
  have hΦ : IsIso Φ := by
    rw [SheafOfModules.isIso_iff_forall_bijective_stalkMap]
    intro x
    obtain ⟨e_x, hπ_surj, hfac⟩ := hstalk_fac x
    have hcomp (s : ↑(stalk (extK ⊗ extE).val.presheaf x)) :
        PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x Φ.val
          (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x π.val s) =
        e_x (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x π.val s) := by
      have hc := LinearMap.congr_fun
        (PresheafOfModules.stalkMapCommRing_comp (S := S.sheaf.obj) x π.val Φ.val) s
      dsimp only [LinearMap.comp_apply] at hc
      rw [← hc, ← hfac]
      exact LinearMap.congr_fun (congrArg (fun k : extK ⊗ extE ⟶ extE_nr ↦
        PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x k.val)
        (Abelian.comp_epiDesc π ψ hker)) s
    have hEq : (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x Φ.val : _ → _) = e_x := by
      funext t; obtain ⟨s, rfl⟩ := hπ_surj t; exact hcomp s
    have hbi : Function.Bijective (PresheafOfModules.stalkMapCommRing (S := S.sheaf.obj) x Φ.val) := by
      rw [hEq]; exact e_x.bijective
    have hbi' : Function.Bijective (ConcreteCategory.hom ((stalkFunctor AddCommGrpCat x).map
        ((PresheafOfModules.toPresheaf (S.sheaf.obj ⋙ forget₂ CommRingCat RingCat)).map Φ.val))) := by
      rwa [← PresheafOfModules.coe_stalkMapCommRing]
    exact hbi'
  exact (det_obj_iso_exteriorPower K hK ⊗ᵢ det_obj_iso_exteriorPower Q hQ) ≪≫
    @asIso _ _ _ _ Φ hΦ ≪≫ (det_obj_iso_exteriorPower E hE).symm

/-- **Determinant multiplicativity in `LineBundleClass S` on short exact sequences.** -/
theorem det_shortExact {S : Scheme.{0}} (K E Q : FiniteLocallyFreeSheaf S)
    {n r : ℕ} (hK : ∀ x : S, K.rank x = n) (hQ : ∀ x : S, Q.rank x = r)
    (hE : ∀ x : S, E.rank x = n + r)
    {f : K.obj ⟶ E.obj} {q : E.obj ⟶ Q.obj} {w : f ≫ q = 0}
    (hS : (ShortComplex.mk f q w).ShortExact) :
    LineBundleClass.mk (FiniteLocallyFreeSheaf.det E) =
      LineBundleClass.mk (FiniteLocallyFreeSheaf.det K) *
        LineBundleClass.mk (FiniteLocallyFreeSheaf.det Q) := by
  rw [← LineBundleClass.mk_tensorObj]
  exact (LineBundleClass.mk_eq_mk_iff.mpr ⟨det_shortExact_iso K E Q hK hQ hE hS⟩).symm

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
