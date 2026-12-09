module

public import Lib.General.Groups.RationalGL2.GL2Monoidal
public import Lib.General.Groups.RationalGL2.MatrixGoodFiltrationHelper6
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs

/-!
# Helper part 7 for `MatrixGoodFiltration`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixGoodFiltrationHelper

universe u

lemma extDegIncl_isInternal (R₀ : Type) [CommRing R₀] (r : ℕ) {ι₀ : Type}
    [DecidableEq ι₀] (b : Module.Basis ι₀ ℤ R₀) :
    DirectSum.IsInternal (fun p : ι₀ × ℕ ↦
      LinearMap.range (toGL2LinearMap ℤ (extDegIncl ℤ R₀ r (b p.1) p.2))) := by
  let inc (p : ι₀ × ℕ) : matrixCoordDegObj ℤ r p.2 ⟶ matrixCoordExtObj ℤ R₀ r :=
    extDegIncl ℤ R₀ r (b p.1) p.2
  let S (p : ι₀ × ℕ) : Submodule ℤ (matrixCoordExtObj ℤ R₀ r) :=
    LinearMap.range (toGL2LinearMap ℤ (inc p))
  let valExt : matrixCoordExtObj ℤ R₀ r →ₗ[ℤ] matrixCoordRing R₀ r :=
    { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  change Function.Bijective (DirectSum.coeLinearMap S)
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    let coeffProj : ι₀ → ℕ → ((Fin r × Fin 2 × Fin 2) →₀ ℕ) → matrixCoordRing R₀ r →ₗ[ℤ] ℤ :=
      fun α₀ d₀ m ↦
      { toFun := fun f ↦ b.repr ((MvPolynomial.homogeneousComponent d₀ f).coeff m) α₀
        map_add' := fun f g ↦ by
          rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, Finsupp.add_apply]
        map_smul' := fun c f ↦ by
          rw [map_zsmul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, map_zsmul,
            Finsupp.smul_apply]; rfl }
    have hproj (y : DirectSum (ι₀ × ℕ) (fun p ↦ S p)) (α₀ : ι₀) (d₀ : ℕ)
        (m : (Fin r × Fin 2 × Fin 2) →₀ ℕ) :
        coeffProj α₀ d₀ m (valExt (DirectSum.coeLinearMap S y)) =
          coeffProj α₀ d₀ m (valExt (y (α₀, d₀)).1) := by
      induction y using DirectSum.induction_on with
      | zero => simp
      | of p s =>
        simp only [DirectSum.coeLinearMap_of]
        by_cases hp : p = (α₀, d₀)
        · subst hp
          rw [DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne p (α₀, d₀) _ (Ne.symm hp)]
          simp only [Submodule.coe_zero, map_zero]
          rcases s with ⟨_, q, rfl⟩
          let vq : matrixCoordRing ℤ r := q.1
          change b.repr ((MvPolynomial.homogeneousComponent d₀
            (MvPolynomial.C (b p.1) * MvPolynomial.map (algebraMap ℤ R₀) vq)).coeff m) α₀ = 0
          by_cases hd : p.2 = d₀
          · have hhom : (MvPolynomial.C (b p.1) * MvPolynomial.map (algebraMap ℤ R₀) vq).IsHomogeneous d₀ :=
              hd ▸ extDegHomDeg R₀ r (b p.1) p.2 q
            have hsame : MvPolynomial.homogeneousComponent d₀
                (MvPolynomial.C (b p.1) * MvPolynomial.map (algebraMap ℤ R₀) vq) =
                MvPolynomial.C (b p.1) * MvPolynomial.map (algebraMap ℤ R₀) vq := by
              ext t
              rw [MvPolynomial.coeff_homogeneousComponent]
              split_ifs with ht
              · rfl
              · by_contra hne
                exact ht (by
                  rw [Finsupp.degree_eq_weight_one]
                  exact hhom fun h ↦ hne h.symm)
            have hne_alpha : p.1 ≠ α₀ := fun hα ↦ hp (Prod.ext hα hd)
            rw [hsame, extDegCoeffMul, map_zsmul, Finsupp.smul_apply, b.repr_self,
              Finsupp.single_eq_of_ne hne_alpha.symm, smul_zero]
          · have hzero : MvPolynomial.homogeneousComponent d₀
                (MvPolynomial.C (b p.1) * MvPolynomial.map (algebraMap ℤ R₀) vq) = 0 := by
              ext t
              rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
              split_ifs with ht
              · by_contra hne
                have hdeg : t.degree = p.2 := by
                  rw [Finsupp.degree_eq_weight_one]
                  exact extDegHomDeg R₀ r (b p.1) p.2 q (by simpa using hne)
                exact hd (hdeg.symm.trans ht)
              · rfl
            rw [hzero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero, Finsupp.zero_apply]
      | add a c ha hc =>
        simp only [map_add, DirectSum.add_apply, Submodule.coe_add, ha, hc]
    refine DFinsupp.ext fun p₀ ↦ Subtype.ext ?_
    rcases p₀ with ⟨α₀, d₀⟩
    rcases (x (α₀, d₀)).2 with ⟨q, hq⟩
    rw [← hq]
    suffices hq0 : q = 0 by rw [hq0, map_zero]; rfl
    apply Subtype.ext
    let vq : matrixCoordRing ℤ r := q.1
    change vq = 0
    ext m
    have hval := hproj x α₀ d₀ m
    rw [hx, map_zero, map_zero, ← hq] at hval
    have hsame : MvPolynomial.homogeneousComponent d₀
        (valExt (toGL2LinearMap ℤ (inc (α₀, d₀)) q)) =
        MvPolynomial.C (b α₀) * MvPolynomial.map (algebraMap ℤ R₀) vq := by
      rw [show valExt (toGL2LinearMap ℤ (inc (α₀, d₀)) q) =
        MvPolynomial.C (b α₀) * MvPolynomial.map (algebraMap ℤ R₀) vq from rfl]
      ext t
      rw [MvPolynomial.coeff_homogeneousComponent]
      split_ifs with ht
      · rfl
      · by_contra hne
        exact ht (by
          rw [Finsupp.degree_eq_weight_one]
          exact extDegHomDeg R₀ r (b α₀) d₀ q fun h ↦ hne h.symm)
    have hcalc : coeffProj α₀ d₀ m (valExt (toGL2LinearMap ℤ (inc (α₀, d₀)) q)) = vq.coeff m := by
      change b.repr ((MvPolynomial.homogeneousComponent d₀
        (valExt (toGL2LinearMap ℤ (inc (α₀, d₀)) q))).coeff m) α₀ = _
      rw [hsame, extDegCoeffMul, map_zsmul, Finsupp.smul_apply, b.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    rw [hcalc] at hval
    exact hval.symm
  · intro f
    let vf : matrixCoordRing R₀ r := valExt f
    let term : ((Fin r × Fin 2 × Fin 2) →₀ ℕ) → ι₀ → DirectSum (ι₀ × ℕ) (fun p ↦ S p) :=
      fun m α ↦ DirectSum.of (fun p ↦ S p) (α, m.degree)
        ⟨b.repr (vf.coeff m) α • toGL2LinearMap ℤ (inc (α, m.degree))
            ⟨MvPolynomial.monomial m 1,
              (MvPolynomial.mem_homogeneousSubmodule _ _).mpr fun t ht ↦ by
                rw [MvPolynomial.coeff_monomial] at ht
                split_ifs at ht with hmt
                · rw [← hmt, Pi.one_def, ← Finsupp.degree_eq_weight_one]
                · contradiction⟩,
          Submodule.smul_mem _ _ ⟨_, rfl⟩⟩
    let x : DirectSum (ι₀ × ℕ) (fun p ↦ S p) :=
      ∑ m ∈ vf.support, ∑ α ∈ (b.repr (vf.coeff m)).support, term m α
    refine ⟨x, ?_⟩
    have hterm (m : (Fin r × Fin 2 × Fin 2) →₀ ℕ) (α : ι₀) :
        valExt (DirectSum.coeLinearMap S (term m α)) =
          MvPolynomial.monomial m (b.repr (vf.coeff m) α • b α) := by
      simp only [term, DirectSum.coeLinearMap_of, map_smul]
      change b.repr (vf.coeff m) α • (MvPolynomial.C (b α) *
        MvPolynomial.map (algebraMap ℤ R₀) (MvPolynomial.monomial m (1 : ℤ))) = _
      rw [MvPolynomial.map_monomial, map_one, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.smul_monomial]
    have htot : valExt (DirectSum.coeLinearMap S x) = vf := by
      dsimp [x]
      rw [map_sum, map_sum]
      calc ∑ m ∈ vf.support, valExt (DirectSum.coeLinearMap S
            (∑ α ∈ (b.repr (vf.coeff m)).support, term m α))
          = ∑ m ∈ vf.support, ∑ α ∈ (b.repr (vf.coeff m)).support,
              MvPolynomial.monomial m (b.repr (vf.coeff m) α • b α) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [map_sum, map_sum]
            exact Finset.sum_congr rfl fun α _ ↦ hterm m α
        _ = ∑ m ∈ vf.support, MvPolynomial.monomial m
              (∑ α ∈ (b.repr (vf.coeff m)).support, b.repr (vf.coeff m) α • b α) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← map_sum (MvPolynomial.monomial m)]
        _ = ∑ m ∈ vf.support, MvPolynomial.monomial m (vf.coeff m) := by
            refine Finset.sum_congr rfl fun m _ ↦ congrArg (MvPolynomial.monomial m) ?_
            simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
              b.linearCombination_repr (vf.coeff m)
        _ = vf := vf.as_sum.symm
    exact htot

/-- For any `ℤ`-free commutative ring `R₀` with trivial `GL₂`-action, `R₀[M₂ʳ]` is a good
`ℤ`-module (`BS2` L648). -/
theorem isGoodIntModule_matrixCoordExtObj (R₀ : Type) [CommRing R₀] [Module.Free ℤ R₀] (r : ℕ) :
    IsGoodIntModule (matrixCoordExtObj ℤ R₀ r) := by
  let ι₀ := Module.Free.ChooseBasisIndex ℤ R₀
  let _ : DecidableEq ι₀ := Classical.decEq ι₀
  let b : Module.Basis ι₀ ℤ R₀ := Module.Free.chooseBasis ℤ R₀
  let eRing : matrixCoordExtObj ℤ R₀ r ≃ₗ[ℤ] matrixCoordRing R₀ r :=
    { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let _ : Module.Free R₀ (matrixCoordRing R₀ r) :=
    Module.Free.of_basis (MvPolynomial.basisMonomials (Fin r × Fin 2 × Fin 2) R₀)
  let _ : Module.Free ℤ (matrixCoordRing R₀ r) := inferInstance
  let _ : Module.Free ℤ (matrixCoordExtObj ℤ R₀ r) := Module.Free.of_equiv eRing.symm
  exact ⟨inferInstance, ι₀ × ℕ, inferInstance, fun p ↦ matrixCoordDegObj ℤ r p.2,
    fun p ↦ extDegIncl ℤ R₀ r (b p.1) p.2, extDegIncl_inj R₀ r b, extDegIncl_isInternal R₀ r b,
    fun p ↦ isGoodFiniteIntModule_matrixCoordDegObj r p.2⟩

lemma tensorGL2_isInternal {V W : GL2Mod ℤ}
    {ι₁ ι₂ : Type} [DecidableEq ι₁] [DecidableEq ι₂]
    {W₁ : ι₁ → GL2Mod ℤ} {W₂ : ι₂ → GL2Mod ℤ}
    {incl₁ : ∀ α, W₁ α ⟶ V} {incl₂ : ∀ β, W₂ β ⟶ W}
    (hint₁ : DirectSum.IsInternal (fun α ↦ LinearMap.range (toGL2LinearMap ℤ (incl₁ α))))
    (hint₂ : DirectSum.IsInternal (fun β ↦ LinearMap.range (toGL2LinearMap ℤ (incl₂ β)))) :
    DirectSum.IsInternal (fun p : ι₁ × ι₂ ↦
      LinearMap.range (toGL2LinearMap ℤ (tensorMapGL2 ℤ (incl₁ p.1) (incl₂ p.2)))) := by
  let incl' : ∀ p : ι₁ × ι₂, tensorGL2 ℤ (W₁ p.1) (W₂ p.2) ⟶ tensorGL2 ℤ V W :=
    fun p ↦ tensorMapGL2 ℤ (incl₁ p.1) (incl₂ p.2)
  let S₁ (α : ι₁) : Submodule ℤ V := LinearMap.range (toGL2LinearMap ℤ (incl₁ α))
  let S₂ (β : ι₂) : Submodule ℤ W := LinearMap.range (toGL2LinearMap ℤ (incl₂ β))
  let S (p : ι₁ × ι₂) : Submodule ℤ (tensorGL2 ℤ V W) := LinearMap.range (toGL2LinearMap ℤ (incl' p))
  let e₁ : DirectSum ι₁ (fun α ↦ S₁ α) ≃ₗ[ℤ] V :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap S₁) hint₁
  let e₂ : DirectSum ι₂ (fun β ↦ S₂ β) ≃ₗ[ℤ] W :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap S₂) hint₂
  let eVW : V ⊗[ℤ] W ≃ₗ[ℤ] tensorGL2 ℤ V W :=
    { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hmem {α : ι₁} {β : ι₂} (s₁ : S₁ α) (s₂ : S₂ β) :
      eVW (s₁.1 ⊗ₜ[ℤ] s₂.1) ∈ S (α, β) := by
    rcases s₁.2 with ⟨u₁, hu₁⟩
    rcases s₂.2 with ⟨u₂, hu₂⟩
    exact ⟨u₁ ⊗ₜ[ℤ] u₂, by rw [← hu₁, ← hu₂]; rfl⟩
  let pairMap (α : ι₁) (β : ι₂) : S₁ α →ₗ[ℤ] (S₂ β →ₗ[ℤ] DirectSum (ι₁ × ι₂) (fun p ↦ S p)) :=
    { toFun := fun s₁ ↦
        { toFun := fun s₂ ↦ DirectSum.lof ℤ (ι₁ × ι₂) (fun p ↦ S p) (α, β)
            ⟨eVW (s₁.1 ⊗ₜ[ℤ] s₂.1), hmem s₁ s₂⟩
          map_add' := fun a b ↦ by
            rw [← map_add (DirectSum.lof ℤ (ι₁ × ι₂) (fun p ↦ S p) (α, β))]
            congr 1; apply Subtype.ext
            change eVW (s₁.1 ⊗ₜ[ℤ] (a.1 + b.1)) = eVW (s₁.1 ⊗ₜ[ℤ] a.1) + eVW (s₁.1 ⊗ₜ[ℤ] b.1)
            rw [TensorProduct.tmul_add, map_add]
          map_smul' := fun c a ↦ by
            rw [← map_smul (DirectSum.lof ℤ (ι₁ × ι₂) (fun p ↦ S p) (α, β))]
            congr 1; apply Subtype.ext
            change eVW (s₁.1 ⊗ₜ[ℤ] (c • a.1)) = c • eVW (s₁.1 ⊗ₜ[ℤ] a.1)
            rw [TensorProduct.tmul_smul, eVW.map_smul] }
      map_add' := fun a b ↦ LinearMap.ext fun s₂ ↦ by
        change (DirectSum.lof ℤ (ι₁ × ι₂) (fun p ↦ S p) (α, β)) _ =
          (DirectSum.lof ℤ (ι₁ × ι₂) (fun p ↦ S p) (α, β)) _ +
            (DirectSum.lof ℤ (ι₁ × ι₂) (fun p ↦ S p) (α, β)) _
        rw [← map_add (DirectSum.lof ℤ (ι₁ × ι₂) (fun p ↦ S p) (α, β))]
        congr 1; apply Subtype.ext
        change eVW ((a.1 + b.1) ⊗ₜ[ℤ] s₂.1) = eVW (a.1 ⊗ₜ[ℤ] s₂.1) + eVW (b.1 ⊗ₜ[ℤ] s₂.1)
        rw [TensorProduct.add_tmul, eVW.map_add]
      map_smul' := fun c a ↦ LinearMap.ext fun s₂ ↦ by
        change (DirectSum.lof ℤ (ι₁ × ι₂) (fun p ↦ S p) (α, β)) _ =
          c • (DirectSum.lof ℤ (ι₁ × ι₂) (fun p ↦ S p) (α, β)) _
        rw [← map_smul (DirectSum.lof ℤ (ι₁ × ι₂) (fun p ↦ S p) (α, β))]
        exact congrArg (DirectSum.lof ℤ (ι₁ × ι₂) (fun p ↦ S p) (α, β)) (Subtype.ext (by
          change eVW ((c • a.1) ⊗ₜ[ℤ] s₂.1) = c • eVW (a.1 ⊗ₜ[ℤ] s₂.1)
          rw [← TensorProduct.smul_tmul', eVW.map_smul])) }
  let B₁ (α : ι₁) : S₁ α →ₗ[ℤ] (DirectSum ι₂ (fun β ↦ S₂ β) →ₗ[ℤ] DirectSum (ι₁ × ι₂) (fun p ↦ S p)) :=
    { toFun := fun s₁ ↦ DirectSum.toModule ℤ ι₂ _ (fun β ↦ pairMap α β s₁)
      map_add' := fun a b ↦ DirectSum.linearMap_ext ℤ fun β ↦ LinearMap.ext fun s₂ ↦ by
        simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.add_apply, map_add]
      map_smul' := fun c a ↦ DirectSum.linearMap_ext ℤ fun β ↦ LinearMap.ext fun s₂ ↦ by
        simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.smul_apply, map_smul,
          RingHom.id_apply] }
  let B : DirectSum ι₁ (fun α ↦ S₁ α) →ₗ[ℤ]
      (DirectSum ι₂ (fun β ↦ S₂ β) →ₗ[ℤ] DirectSum (ι₁ × ι₂) (fun p ↦ S p)) :=
    DirectSum.toModule ℤ ι₁ _ B₁
  let Φ' : V ⊗[ℤ] W →ₗ[ℤ] DirectSum (ι₁ × ι₂) (fun p ↦ S p) :=
    { toFun := fun z ↦
        TensorProduct.lift B (TensorProduct.map e₁.symm.toLinearMap e₂.symm.toLinearMap z)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by rw [map_smul, map_smul, RingHom.id_apply] }
  let Φ : tensorGL2 ℤ V W →ₗ[ℤ] DirectSum (ι₁ × ι₂) (fun p ↦ S p) :=
    Φ'.comp eVW.symm.toLinearMap
  have hΦ'_tmul (v : V) (w : W) : Φ' (v ⊗ₜ[ℤ] w) = B (e₁.symm v) (e₂.symm w) := by
    change TensorProduct.lift B
      (TensorProduct.map e₁.symm.toLinearMap e₂.symm.toLinearMap (v ⊗ₜ[ℤ] w)) = _
    rw [TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearEquiv.coe_coe, TensorProduct.lift.tmul]
  have hLift (a : DirectSum ι₁ (fun α ↦ S₁ α)) (b : DirectSum ι₂ (fun β ↦ S₂ β)) :
      DirectSum.coeLinearMap S (TensorProduct.lift B (a ⊗ₜ[ℤ] b)) =
        DirectSum.coeLinearMap S₁ a ⊗ₜ[ℤ] DirectSum.coeLinearMap S₂ b := by
    induction a using DirectSum.induction_on with
    | zero => simp; rfl
    | of α s₁ =>
      induction b using DirectSum.induction_on with
      | zero => simp; rfl
      | of β s₂ =>
        change DirectSum.coeLinearMap S (TensorProduct.lift B
          (DirectSum.lof ℤ ι₁ (fun α' ↦ S₁ α') α s₁ ⊗ₜ[ℤ]
            DirectSum.lof ℤ ι₂ (fun β' ↦ S₂ β') β s₂)) = _
        simp only [B, B₁, pairMap, TensorProduct.lift.tmul, DirectSum.toModule_lof,
          LinearMap.coe_mk, AddHom.coe_mk]
        change DirectSum.coeLinearMap S (DirectSum.of (fun p ↦ S p) (α, β) _) = _
        rw [DirectSum.coeLinearMap_of, DirectSum.coeLinearMap_of, DirectSum.coeLinearMap_of]
        rfl
      | add b₁ b₂ hb₁ hb₂ =>
        simp only [TensorProduct.tmul_add, map_add, hb₁, hb₂]
        rfl
    | add a₁ a₂ ha₁ ha₂ =>
      simp only [TensorProduct.add_tmul, map_add, ha₁, ha₂]
      rfl
  change Function.Bijective (DirectSum.coeLinearMap S)
  refine ⟨Function.LeftInverse.injective (g := Φ) ?_, Function.RightInverse.surjective (g := Φ) ?_⟩
  · intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of p s =>
      rcases p with ⟨α, β⟩
      rcases s with ⟨_, w, rfl⟩
      let e_ab : W₁ α ⊗[ℤ] W₂ β ≃ₗ[ℤ] tensorGL2 ℤ (W₁ (α, β).1) (W₂ (α, β).2) :=
        { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl,
          right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let f_ab : W₁ α ⊗[ℤ] W₂ β →ₗ[ℤ] V ⊗[ℤ] W :=
        TensorProduct.map (toGL2LinearMap ℤ (incl₁ α)) (toGL2LinearMap ℤ (incl₂ β))
      let g_ab : W₁ α ⊗[ℤ] W₂ β →ₗ[ℤ] tensorGL2 ℤ V W :=
        (toGL2LinearMap ℤ (incl' (α, β))).comp e_ab.toLinearMap
      have hw : ∀ u : W₁ α ⊗[ℤ] W₂ β,
          Φ' (f_ab u) =
            DirectSum.of (fun p ↦ S p) (α, β) ⟨g_ab u, e_ab u, rfl⟩ := by
        intro u
        induction u using TensorProduct.inductionOn with
        | add u₁ u₂ hu₁ hu₂ =>
          rw [map_add, map_add, hu₁, hu₂, ← map_add (DirectSum.of (fun p ↦ S p) (α, β))]
          exact congrArg (DirectSum.of (fun p ↦ S p) (α, β))
            (Subtype.ext (map_add g_ab u₁ u₂).symm)
        | tmul u₁ u₂ =>
          have h1 : e₁.symm (toGL2LinearMap ℤ (incl₁ α) u₁) =
              DirectSum.lof ℤ ι₁ (fun α' ↦ S₁ α') α
                ⟨toGL2LinearMap ℤ (incl₁ α) u₁, LinearMap.mem_range_self _ u₁⟩ := by
            rw [LinearEquiv.symm_apply_eq]
            change toGL2LinearMap ℤ (incl₁ α) u₁ = DirectSum.coeLinearMap S₁
              (DirectSum.of (fun α' ↦ S₁ α') α
                ⟨toGL2LinearMap ℤ (incl₁ α) u₁, LinearMap.mem_range_self _ u₁⟩)
            rw [DirectSum.coeLinearMap_of]
          have h2 : e₂.symm (toGL2LinearMap ℤ (incl₂ β) u₂) =
              DirectSum.lof ℤ ι₂ (fun β' ↦ S₂ β') β
                ⟨toGL2LinearMap ℤ (incl₂ β) u₂, LinearMap.mem_range_self _ u₂⟩ := by
            rw [LinearEquiv.symm_apply_eq]
            change toGL2LinearMap ℤ (incl₂ β) u₂ = DirectSum.coeLinearMap S₂
              (DirectSum.of (fun β' ↦ S₂ β') β
                ⟨toGL2LinearMap ℤ (incl₂ β) u₂, LinearMap.mem_range_self _ u₂⟩)
            rw [DirectSum.coeLinearMap_of]
          have hlhs : Φ' (f_ab (u₁ ⊗ₜ[ℤ] u₂)) =
              DirectSum.lof ℤ (ι₁ × ι₂) (fun p ↦ S p) (α, β)
                ⟨eVW (toGL2LinearMap ℤ (incl₁ α) u₁ ⊗ₜ[ℤ] toGL2LinearMap ℤ (incl₂ β) u₂),
                  u₁ ⊗ₜ[ℤ] u₂, rfl⟩ := by
            change Φ' (toGL2LinearMap ℤ (incl₁ α) u₁ ⊗ₜ[ℤ] toGL2LinearMap ℤ (incl₂ β) u₂) = _
            rw [hΦ'_tmul, h1, h2]
            simp only [B, B₁, pairMap, DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]
          exact hlhs
      rw [DirectSum.coeLinearMap_of]
      exact hw w
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
  · intro z
    have hz : ∀ w : V ⊗[ℤ] W, DirectSum.coeLinearMap S (Φ' w) = w := by
      intro w
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ hw₁ hw₂ =>
        rw [map_add, map_add, hw₁, hw₂]
        rfl
      | tmul v w =>
        change DirectSum.coeLinearMap S (TensorProduct.lift B (e₁.symm v ⊗ₜ[ℤ] e₂.symm w)) =
          v ⊗ₜ[ℤ] w
        rw [hLift]
        exact congrArg₂ (· ⊗ₜ[ℤ] ·) (e₁.apply_symm_apply v) (e₂.apply_symm_apply w)
    exact hz z

end MatrixGoodFiltrationHelper

end RationalGL2
