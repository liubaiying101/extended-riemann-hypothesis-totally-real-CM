module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ComplexDetNatStep
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DvrHFreeLoc
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.SheafAltTensor
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.StalkComplexHomology
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ValuationCancelAlg
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ValuationCancelAux
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-!
# Stalk-to-Generic Homology, Biproduct, and Determinant Bridges (Link 6)

1. `subsingleton_stalk_of_isZero` & `biproductStalkEquiv`: stalk of a zero sheaf is subsingleton,
   and `(⨁ fun _ : Fin d ↦ M)_x ≃ₗ (Fin d → M_x)`, natural in `stalkToGeneric`.
2. `detXStalkEquiv` & `detXStalkEquiv_stalkToGeneric`: `(det E)_η ≃ₗ detC (stalkComplex C η) k`,
   compatible with `stalkToGeneric`.
3. `quotTorsionPiEquiv`, `length_torsion_eq_mul_of_equiv_pi`, `torsion_eq_bot_of_equiv_free`:
   transfers `V`-bases and torsion lengths across `H₁ ≃ₗ (Fin d → H₂)` and `H ≃ₗ L` (free).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TopCat.Presheaf TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

variable {S : Scheme.{0}}

/-! ### 1. Zero Stalks, Biproduct Stalks, and Determinant Stalk Identification -/

/-- Stalk of a zero `𝒪_S`-module is `Subsingleton`. -/
lemma subsingleton_stalk_of_isZero {M : S.Modules} (hM : IsZero M) (x : S) :
    Subsingleton (M.presheaf.stalk x) := by
  have hz : (𝟙 M : M ⟶ M) = 0 := hM.eq_of_src _ _
  refine subsingleton_of_forall_eq 0 fun m ↦ ?_
  obtain ⟨U, hxU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  have hs : s = 0 := by
    have := congrArg (fun φ : M ⟶ M ↦ φ.app U s) hz
    simpa using this
  rw [hs, map_zero]

/-- Canonical stalk equivalence `(⨁ fun _ : Fin d ↦ M)_x ≃ₗ[𝒪_{S,x}] (Fin d → M_x)`. -/
def biproductStalkEquiv (M : S.Modules) (d : ℕ) (x : S) :
    (⨁ (fun _ : Fin d ↦ M)).presheaf.stalk x ≃ₗ[S.presheaf.stalk x]
      (Fin d → M.presheaf.stalk x) := by
  let toF : (⨁ (fun _ : Fin d ↦ M)).presheaf.stalk x →ₗ[S.presheaf.stalk x]
      (Fin d → M.presheaf.stalk x) :=
    LinearMap.pi (fun i ↦ (biproduct.π (fun _ : Fin d ↦ M) i).stalkₗ x)
  let invF : (Fin d → M.presheaf.stalk x) →ₗ[S.presheaf.stalk x]
      (⨁ (fun _ : Fin d ↦ M)).presheaf.stalk x :=
    ∑ i : Fin d, ((biproduct.ι (fun _ : Fin d ↦ M) i).stalkₗ x).comp (LinearMap.proj i)
  refine LinearEquiv.ofLinearMap toF invF ?_ ?_
  · apply LinearMap.ext; intro f; funext i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.pi_apply,
      LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply, map_sum]
    rw [Finset.sum_eq_single i]
    · rw [← LinearMap.comp_apply, ← Scheme.Modules.Hom.stalkₗ_comp, biproduct.ι_π_self,
        Scheme.Modules.Hom.stalkₗ_id, LinearMap.id_apply]
    · intro j _ hji
      rw [← LinearMap.comp_apply, ← Scheme.Modules.Hom.stalkₗ_comp, biproduct.ι_π_ne _ hji,
        Scheme.Modules.Hom.stalkₗ_zero, LinearMap.zero_apply]
    · intro h; exact absurd (Finset.mem_univ i) h
  · apply LinearMap.ext; intro m
    simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.proj_apply, LinearMap.pi_apply]
    obtain ⟨U, hxU, s, rfl⟩ := (⨁ (fun _ : Fin d ↦ M)).presheaf.exists_germ_eq m
    have hsum : ∑ i : Fin d, biproduct.π (fun _ : Fin d ↦ M) i ≫
        biproduct.ι (fun _ : Fin d ↦ M) i = 𝟙 _ := biproduct.total
    have h1 : ∑ i : Fin d, (biproduct.ι (fun _ : Fin d ↦ M) i).stalkₗ x
        ((biproduct.π (fun _ : Fin d ↦ M) i).stalkₗ x
          ((⨁ (fun _ : Fin d ↦ M)).presheaf.germ U x hxU s)) =
        (∑ i : Fin d, (biproduct.π (fun _ : Fin d ↦ M) i ≫
          biproduct.ι (fun _ : Fin d ↦ M) i).stalkₗ x)
          ((⨁ (fun _ : Fin d ↦ M)).presheaf.germ U x hxU s) := by
      rw [LinearMap.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Scheme.Modules.Hom.stalkₗ_comp, LinearMap.comp_apply]
    rw [h1]
    have hstalk_sum : ∀ (t : Finset (Fin d))
        (g : Fin d → (⨁ (fun _ : Fin d ↦ M) ⟶ ⨁ (fun _ : Fin d ↦ M))),
        (∑ i ∈ t, (g i).stalkₗ x) = (∑ i ∈ t, g i).stalkₗ x := by
      intro t g
      induction t using Finset.induction_on with
      | empty => simp [Scheme.Modules.Hom.stalkₗ_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
        ext z
        obtain ⟨W, hxW, w, rfl⟩ := (⨁ (fun _ : Fin d ↦ M)).presheaf.exists_germ_eq z
        simp only [LinearMap.add_apply, Scheme.Modules.Hom.stalkₗ_germ]
        exact (map_add _ _ _).symm
    rw [hstalk_sum, hsum, Scheme.Modules.Hom.stalkₗ_id, LinearMap.id_apply]

lemma biproductStalkEquiv_stalkToGeneric [IsIntegral S] (M : S.Modules) (d : ℕ) (y : S)
    (m : (⨁ (fun _ : Fin d ↦ M)).presheaf.stalk y) (i : Fin d) :
    biproductStalkEquiv M d (genericPoint S) (stalkToGeneric (⨁ (fun _ : Fin d ↦ M)) y m) i =
      stalkToGeneric M y (biproductStalkEquiv M d y m i) :=
  (stalkToGeneric_naturality (biproduct.π (fun _ : Fin d ↦ M) i) y m).symm

/-- Canonical generic-stalk identification `(det E)_η ≃ₗ[K] detC (stalkComplex C η) k`. -/
def detXStalkEquiv [IsIntegral S] {N : ℕ} (C : CochainComplex S.Modules ℕ)
    (h0 : ∀ k, N ≤ k → IsZero (C.X k)) (k : ℕ)
    (E : FiniteLocallyFreeSheaf S) {r : ℕ} (hr : ∀ x : S, E.rank x = r)
    (eX : C.X k ≅ E.obj) :
    (FiniteLocallyFreeSheaf.det E).obj.presheaf.stalk (genericPoint S) ≃ₗ[S.functionField]
      detC (stalkComplex C N h0 (genericPoint S)) k := by
  have hfin : Module.finrank S.functionField ((stalkComplex C N h0 (genericPoint S)).obj k) = r := by
    change Module.finrank S.functionField ((C.X k).presheaf.stalk (genericPoint S)) = r
    rw [(isoStalkEquiv eX (genericPoint S)).finrank_eq, E.finrank_stalk, hr]
  exact (detStalkEquiv E hr (genericPoint S)).trans <|
    (exteriorPowerMapEquiv (r := r) (isoStalkEquiv eX (genericPoint S)).symm).trans
      (exteriorPowerCongr S.functionField _ hfin.symm)

lemma detXStalkEquiv_stalkToGeneric [IsIntegral S] {N : ℕ} (C : CochainComplex S.Modules ℕ)
    (h0 : ∀ k, N ≤ k → IsZero (C.X k)) [∀ k, (C.X k).IsQuasicoherent] (k : ℕ)
    (E : FiniteLocallyFreeSheaf S) {r : ℕ} (hr : ∀ x : S, E.rank x = r)
    (eX : C.X k ≅ E.obj) (y : S)
    (bE : Module.Basis (Fin r) (S.presheaf.stalk y) (E.obj.presheaf.stalk y)) :
    let bC : Module.Basis (Fin r) (S.presheaf.stalk y) ((stalkComplex C N h0 y).obj k) :=
      bE.map (isoStalkEquiv eX y).symm
    detXStalkEquiv C h0 k E hr eX
        (stalkToGeneric (FiniteLocallyFreeSheaf.det E).obj y
          ((detStalkEquiv E hr y).symm (exteriorPower.ιMulti (S.presheaf.stalk y) r bE))) =
      detLineEquiv (baseChangeStalkEquiv (C.X k) y) (detBasisVec (bC.baseChange S.functionField)) := by
  intro bC
  have hfin : Module.finrank S.functionField ((stalkComplex C N h0 (genericPoint S)).obj k) = r := by
    change Module.finrank S.functionField ((C.X k).presheaf.stalk (genericPoint S)) = r
    rw [(isoStalkEquiv eX (genericPoint S)).finrank_eq, E.finrank_stalk, hr]
  dsimp only [detXStalkEquiv, LinearEquiv.trans_apply]
  rw [detStalkEquiv_stalkToGeneric E hr y bE]
  change exteriorPowerCongr S.functionField _ hfin.symm
      (exteriorPower.map r (isoStalkEquiv eX (genericPoint S)).symm.toLinearMap
        (exteriorPower.ιMulti S.functionField r fun i ↦ stalkToGeneric E.obj y (bE i))) = _
  rw [exteriorPower.map_apply_ιMulti, exteriorPowerCongr_ιMulti]
  have hR : detLineEquiv (baseChangeStalkEquiv (C.X k) y) (detBasisVec (bC.baseChange S.functionField)) =
      exteriorPower.ιMulti S.functionField _
        (fun i ↦ baseChangeStalkEquiv (C.X k) y (1 ⊗ₜ[S.presheaf.stalk y] bC (finCongr hfin i))) := by
    dsimp only [detLineEquiv, detBasisVec, LinearEquiv.trans_apply]
    rw [exteriorPowerCongr_ιMulti]
    change exteriorPowerCongr S.functionField ((C.X k).presheaf.stalk (genericPoint S)) _
      (exteriorPower.map _ (baseChangeStalkEquiv (C.X k) y).toLinearMap (exteriorPower.ιMulti _ _ _)) = _
    rw [exteriorPower.map_apply_ιMulti, exteriorPowerCongr_ιMulti]
    congr 1; funext i
    simp only [Function.comp_apply]
    change baseChangeStalkEquiv (C.X k) y ((bC.baseChange S.functionField) _) = _
    rw [Module.Basis.baseChange_apply]
    exact congrArg (fun j ↦ baseChangeStalkEquiv (C.X k) y ((1 : S.functionField) ⊗ₜ[S.presheaf.stalk y] bC j))
      (Fin.ext rfl)
  refine (?_ : _ = _).trans hR.symm
  congr 1; funext i
  let m : (C.X k).presheaf.stalk y := bC (finCongr hfin i)
  change (eX.inv.stalkₗ (genericPoint S)) (stalkToGeneric E.obj y (bE (finCongr hfin i))) =
    baseChangeStalkEquiv (C.X k) y (1 ⊗ₜ[S.presheaf.stalk y] m)
  rw [baseChangeStalkEquiv_tmul, one_smul, ← stalkToGeneric_naturality eX.inv y (bE _)]
  rfl

/-! ### 2. Torsion-Free Quotient Equivalences over a Domain -/

/-- Over a domain `V`, `e : H₁ ≃ₗ[V] (Fin d → H₂)` induces `H₁ / tors ≃ₗ[V] (Fin d → H₂ / tors)`. -/
def quotTorsionPiEquiv {V H₁ H₂ : Type} [CommRing V] [IsDomain V]
    [AddCommGroup H₁] [Module V H₁] [AddCommGroup H₂] [Module V H₂] (d : ℕ)
    (e : H₁ ≃ₗ[V] (Fin d → H₂)) :
    (H₁ ⧸ Submodule.torsion V H₁) ≃ₗ[V] (Fin d → (H₂ ⧸ Submodule.torsion V H₂)) := by
  let φ : H₁ →ₗ[V] (Fin d → (H₂ ⧸ Submodule.torsion V H₂)) :=
    LinearMap.pi fun i ↦ (Submodule.torsion V H₂).mkQ.comp ((LinearMap.proj i).comp e.toLinearMap)
  have hker : LinearMap.ker φ = Submodule.torsion V H₁ := by
    ext x
    simp only [φ, LinearMap.mem_ker, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, funext_iff, Pi.zero_apply]
    constructor
    · intro h
      choose r hr using fun i : Fin d ↦ h i
      refine ⟨∏ i : Fin d, r i, ?_⟩
      apply e.injective
      rw [map_zero]
      ext i
      obtain ⟨q, hq⟩ : r i ∣ ∏ j : Fin d, r j := Finset.dvd_prod_of_mem r (Finset.mem_univ i)
      have hq' : (∏ j : Fin d, r j : V) = (q : V) * (r i : V) := by
        simpa [Submonoid.coe_mul, mul_comm] using congrArg Subtype.val hq
      have hsmul : e ((∏ j : Fin d, r j) • x) = ((∏ j : Fin d, r j : nonZeroDivisors V) : V) • e x :=
        e.map_smul _ x
      have hcoe : ((∏ j : Fin d, r j : nonZeroDivisors V) : V) = ∏ j : Fin d, (r j : V) :=
        map_prod (nonZeroDivisors V).subtype r Finset.univ
      rw [hsmul, hcoe, Pi.smul_apply, hq', mul_smul]
      have hri : (r i : V) • e x i = 0 := hr i
      rw [hri, smul_zero]; rfl
    · rintro ⟨r, hr⟩ i
      refine ⟨r, ?_⟩
      change (r : V) • e x i = 0
      have h1 := congrFun (congrArg e hr) i
      rw [show e (r • x) = (r : V) • e x from e.map_smul (r : V) x, map_zero] at h1
      exact h1
  have hsurj : Function.Surjective φ := by
    intro f
    choose g hg using fun i : Fin d ↦ Submodule.mkQ_surjective (Submodule.torsion V H₂) (f i)
    refine ⟨e.symm g, ?_⟩
    ext i
    simp [φ, hg i]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)

/-- Over a domain `V`, `e : H₁ ≃ₗ[V] (Fin d → H₂)` multiplies torsion length by `d`. -/
lemma length_torsion_eq_mul_of_equiv_pi {V H₁ H₂ : Type} [CommRing V] [IsDomain V]
    [AddCommGroup H₁] [Module V H₁] [AddCommGroup H₂] [Module V H₂] (d : ℕ)
    (e : H₁ ≃ₗ[V] (Fin d → H₂)) :
    Module.length V (Submodule.torsion V H₁) = d * Module.length V (Submodule.torsion V H₂) := by
  let et : Submodule.torsion V H₁ ≃ₗ[V] Submodule.torsion V (Fin d → H₂) :=
    (e.submoduleMap (Submodule.torsion V H₁)).trans <| LinearEquiv.ofEq _ _ (by
      ext y
      simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, ⟨r, hr⟩, rfl⟩
        exact ⟨r, by
          change (r : V) • e x = 0
          rw [← e.map_smul (r : V) x, show (r : V) • x = 0 from hr, map_zero]⟩
      · rintro ⟨r, hr⟩
        refine ⟨e.symm y, ⟨r, ?_⟩, e.apply_symm_apply y⟩
        change (r : V) • e.symm y = 0
        rw [← e.symm.map_smul (r : V) y, show (r : V) • y = 0 from hr, map_zero])
  rw [et.length_eq, length_torsion_pi]

/-- Over a domain `V`, a module equivalent to a free module has zero torsion. -/
lemma torsion_eq_bot_of_equiv_free {V H L : Type} [CommRing V] [IsDomain V]
    [AddCommGroup H] [Module V H] [AddCommGroup L] [Module V L] {r : ℕ}
    (bL : Module.Basis (Fin r) V L) (e : H ≃ₗ[V] L) :
    Submodule.torsion V H = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨c, hc⟩
  apply e.injective
  rw [map_zero]
  have h1 : (c : V) • e x = 0 := by
    rw [← e.map_smul (c : V) x, show (c : V) • x = 0 from hc, map_zero]
  apply bL.ext_elem; intro i
  have h2 := congrArg (fun z ↦ bL.repr z i) h1
  rw [_root_.map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero,
    Pi.zero_apply] at h2
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact (mul_eq_zero.mp h2).resolve_left (nonZeroDivisors.ne_zero c.2)

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
