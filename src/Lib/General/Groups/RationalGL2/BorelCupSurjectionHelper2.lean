module

public import Lib.General.Groups.RationalGL2.BorelCupSurjectionHelper1
import Lib.General.Groups.RationalGL2.BorelFiniteGenBase
import Lib.General.Groups.RationalGL2.CohomologyBaseChange
import Lib.General.Groups.RationalGL2.TiltingBase
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Helper part 2 for `BorelCupSurjection`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace BorelCupSurjectionHelper

universe u

lemma surjective_of_forall_zmod_lTensor_surjective
    {A B : Type*} [AddCommGroup A] [mA : Module ℤ A]
    [AddCommGroup B] [mB : Module ℤ B] [Module.Finite ℤ B]
    (f : A →ₗ[ℤ] B)
    (h : ∀ p : ℕ, [Fact p.Prime] → Function.Surjective (f.lTensor (ZMod p))) :
    Function.Surjective f := by
  have hA : mA = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  have hB : mB = AddCommGroup.toIntModule B := Subsingleton.elim _ _
  subst hA; subst hB
  let Q := B ⧸ LinearMap.range f
  have hsub : Subsingleton Q := by
    refine subsingleton_of_forall_zmod_tensor_subsingleton Q fun p _ ↦ ?_
    refine (subsingleton_iff_forall_eq 0).mpr fun z ↦ ?_
    let qMap : (ZMod p ⊗[ℤ] B) →ₗ[ℤ] (ZMod p ⊗[ℤ] Q) :=
      LinearMap.lTensor (ZMod p) (LinearMap.range f).mkQ.toAddMonoidHom.toIntLinearMap
    have hq0 : ∀ w : ZMod p ⊗[ℤ] A, qMap ((LinearMap.lTensor (ZMod p) f) w) = 0 := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
      | tmul c' a =>
        change c' ⊗ₜ[ℤ] ((LinearMap.range f).mkQ (f a)) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (LinearMap.range f)).mpr ⟨a, rfl⟩,
          TensorProduct.tmul_zero]
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [hu, hv, add_zero]
    | tmul c q =>
      induction q using Submodule.Quotient.induction_on with
      | _ b =>
        obtain ⟨w, hw⟩ := h p (c ⊗ₜ[ℤ] b)
        change qMap (c ⊗ₜ[ℤ] b) = 0
        rw [← hw]
        exact hq0 w
  intro b
  have hb : (LinearMap.range f).mkQ b = 0 := Subsingleton.elim _ _
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hb

noncomputable def twistBEquiv (R : Type u) [CommRing R] (V : GL2Mod R) (j : ℤ) :
    (twistBModule R V j : Type u) ≃ₗ[R] (V : Type u) :=
  TensorProduct.rid R ((resB R).obj V)

lemma twistBEquiv_map (R : Type u) [CommRing R] {V W : GL2Mod R} (f : V ⟶ W) (j : ℤ)
    (x : twistBModule R V j) :
    twistBEquiv R W j (twistBModuleMap R f j x) = f (twistBEquiv R V j x) := by
  let L₁ : (twistBModule R V j : Type u) →ₗ[R] (W : Type u) :=
    (twistBEquiv R W j).toLinearMap.comp (twistBModuleMap R f j).toLinearMap
  let L₂ : (twistBModule R V j : Type u) →ₗ[R] (W : Type u) :=
    f.toLinearMap.comp (twistBEquiv R V j).toLinearMap
  have hL : L₁ = L₂ := TensorProduct.ext' fun (v : (resB R).obj V) (r : charModule R j (-j)) ↦ by
    let r' : R := r
    change twistBEquiv R W j (((resB R).map f v) ⊗ₜ[R] r') = f (twistBEquiv R V j (v ⊗ₜ[R] r'))
    change r' • f v = f (r' • v)
    exact (map_smul f.toLinearMap r' v).symm
  exact LinearMap.congr_fun hL x

/-- For every finite-rank good `ℤ`-module `W` and every `i : ℕ`, the canonical evaluation map
`Hⁱ(B, ℤ(i)) ⊗_ℤ H⁰(GL₂, W) → Hⁱ(B, W(i))` is surjective (from `TiltingBase` Lemma 7.8(2)–(4)). -/
theorem borelTwistEval_surjective_of_isGoodFiniteIntModule {W : GL2Mod ℤ}
    (hW : IsGoodFiniteIntModule W) (i : ℕ) :
    Function.Surjective (borelTwistEval W i) := by
  match i with
  | 0 => exact borelTwistEval_zero_surjective hW.1
  | 1 =>
    obtain ⟨e, he⟩ := lemma78_degree_one_iso
    have htriv : IsGoodIntModule (trivialGL2 ℤ) :=
      isGoodIntModule_of_isGoodFiniteIntModule isGoodFiniteIntModule_basic.1
    have hW' : IsGoodIntModule W := isGoodIntModule_of_isGoodFiniteIntModule hW
    let c₁ := (e (trivialGL2 ℤ) htriv).symm trivialGL2H0Unit
    intro y
    let a := e W hW' y
    refine ⟨c₁ ⊗ₜ[ℤ] a, (e W hW').injective ?_⟩
    rw [borelTwistEval_tmul]
    change (e W hW') (((borelCohomologyFunctor ℤ 1).map (twistBModuleMap ℤ (gl2H0ToHom W a) 1)).hom c₁) = _
    rw [he htriv hW' (gl2H0ToHom W a) c₁]
    dsimp only [c₁]
    rw [LinearEquiv.apply_symm_apply, gl2Cohomology_map_gl2H0ToHom_unit]
  | k + 2 =>
    set j := k + 2
    have hj : 2 ≤ j := by omega
    have _ : Module.Finite ℤ W := hW.2.1
    have _ : Module.Finite ℤ (twistBModule ℤ W (j : ℤ)) :=
      Module.Finite.equiv (twistBEquiv ℤ W (j : ℤ)).symm
    have _ : Module.Finite ℤ (borelCohomology ℤ (twistBModule ℤ W (j : ℤ)) j) :=
      borelCohomology_finite_of_finite_int (twistBModule ℤ W (j : ℤ)) j
    refine surjective_of_forall_zmod_lTensor_surjective (borelTwistEval W j) fun p _ ↦ ?_
    by_cases hp : 2 < p
    · have _ := lemma78_odd_prime_vanishing
        (isGoodIntModule_of_isGoodFiniteIntModule hW) hj p hp
      exact fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
    · have hp2 : p = 2 := by have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le; omega
      subst hp2
      obtain ⟨s, hs_surj, hs_nat⟩ := lemma78_zmod2_natural_surjection hj
      have htriv : IsGoodIntModule (trivialGL2 ℤ) :=
        isGoodIntModule_of_isGoodFiniteIntModule isGoodFiniteIntModule_basic.1
      have hW' : IsGoodIntModule W := isGoodIntModule_of_isGoodFiniteIntModule hW
      obtain ⟨c, hc⟩ := zmod_tensor_eq_one_tmul'
        (s (trivialGL2 ℤ) htriv ((1 : ZMod 2) ⊗ₜ[ℤ] trivialGL2H0Unit))
      intro y
      obtain ⟨x, rfl⟩ := hs_surj W hW' y
      obtain ⟨a, rfl⟩ := zmod_tensor_eq_one_tmul' x
      refine ⟨(1 : ZMod 2) ⊗ₜ[ℤ] (c ⊗ₜ[ℤ] a), ?_⟩
      have hnat := hs_nat htriv hW' (gl2H0ToHom W a) ((1 : ZMod 2) ⊗ₜ[ℤ] trivialGL2H0Unit)
      erw [LinearMap.baseChange_tmul, gl2Cohomology_map_gl2H0ToHom_unit, hc,
        LinearMap.baseChange_tmul] at hnat
      erw [LinearMap.lTensor_tmul, borelTwistEval_tmul]
      exact hnat.symm

lemma isInternal_submodule_of_addEquiv {ι : Type*} [DecidableEq ι]
    {M V : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup V] [Module ℤ V]
    (S' : ι → Submodule ℤ M) (S : ι → Submodule ℤ V)
    (eV : M ≃+ V) (hmem : ∀ α x, x ∈ S' α ↔ eV x ∈ S α)
    (hsum : DirectSum.IsInternal S) :
    DirectSum.IsInternal S' := by
  let rngEquiv : ∀ α, S' α ≃+ S α := fun α ↦
    { toFun := fun x ↦ ⟨eV x.1, (hmem α x.1).mp x.2⟩
      invFun := fun x ↦ ⟨eV.symm x.1, (hmem α (eV.symm x.1)).mpr (by simp)⟩
      left_inv := fun x ↦ Subtype.ext (eV.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (eV.apply_symm_apply x.1)
      map_add' := fun x y ↦ Subtype.ext (eV.map_add x.1 y.1) }
  let g : (DirectSum ι fun α ↦ S' α) ≃+ (DirectSum ι fun α ↦ S α) :=
    { toFun := DirectSum.map fun α ↦ (rngEquiv α).toAddMonoidHom
      invFun := DirectSum.map fun α ↦ (rngEquiv α).symm.toAddMonoidHom
      left_inv := fun u ↦ DirectSum.ext fun α ↦ by simp [DirectSum.map_apply]
      right_inv := fun u ↦ DirectSum.ext fun α ↦ by simp [DirectSum.map_apply]
      map_add' := fun _ _ ↦ map_add _ _ _ }
  have hcomp : ∀ u, eV ((DirectSum.coeAddMonoidHom S') u) =
      (DirectSum.coeAddMonoidHom S) (g u) := fun u ↦ by
    induction u using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | of α x =>
      change eV ((DirectSum.coeAddMonoidHom S') (DirectSum.of (fun α ↦ ↥(S' α)) α x)) =
        (DirectSum.coeAddMonoidHom S)
          (DirectSum.map (fun α ↦ (rngEquiv α).toAddMonoidHom)
            (DirectSum.of (fun α ↦ ↥(S' α)) α x))
      rw [DirectSum.coeAddMonoidHom_of, DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
      rfl
  refine ⟨fun u v huv ↦ g.injective (hsum.1 ?_), fun v ↦ ?_⟩
  · rw [← hcomp u, ← hcomp v, huv]
  · obtain ⟨w, hw⟩ := hsum.2 (eV v)
    refine ⟨g.symm w, eV.injective ?_⟩
    rw [hcomp, g.apply_symm_apply, hw]

lemma borelCohomology_directSum_decomp {ι : Type} [DecidableEq ι]
    (M : BMod ℤ) (W' : ι → BMod ℤ) (incl' : ∀ α, W' α ⟶ M)
    (hinj' : ∀ α, Function.Injective (toBLinearMap ℤ (incl' α)))
    (hsum' : DirectSum.IsInternal (fun α ↦ LinearMap.range (toBLinearMap ℤ (incl' α))))
    (i : ℕ) (y : borelCohomology ℤ M i) :
    ∃ (s : Finset ι) (u : ∀ α, borelCohomology ℤ (W' α) i),
      y = ∑ α ∈ s, ((borelCohomologyFunctor ℤ i).map (incl' α)).hom (u α) := by
  classical
  obtain ⟨e, he⟩ := cohomology_directSum_equiv M W' incl' hinj' hsum' i
  let u := e.symm y
  refine ⟨u.support, fun α ↦ u α, ?_⟩
  conv_lhs => rw [← e.apply_symm_apply y]
  change e u = _
  conv_lhs => rw [← DirectSum.sum_support_of u, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ he α (u α)

lemma twistBModule_map_injective {V W : GL2Mod ℤ} (f : V ⟶ W)
    (hf : Function.Injective (toGL2LinearMap ℤ f)) (j : ℤ) :
    Function.Injective (toBLinearMap ℤ (twistBModuleMap ℤ f j)) := fun x y hxy ↦
  (twistBEquiv ℤ V j).injective (hf (by
    change f (twistBEquiv ℤ V j x) = f (twistBEquiv ℤ V j y)
    rw [← twistBEquiv_map ℤ f j x, ← twistBEquiv_map ℤ f j y]
    exact congrArg (twistBEquiv ℤ W j) hxy))

lemma twistBModule_isInternal_range {ι : Type} [DecidableEq ι]
    {V : GL2Mod ℤ} {W : ι → GL2Mod ℤ} (incl : ∀ α, W α ⟶ V)
    (hsum : DirectSum.IsInternal (fun α ↦ LinearMap.range (toGL2LinearMap ℤ (incl α)))) (j : ℤ) :
    DirectSum.IsInternal
      (fun α ↦ LinearMap.range (toBLinearMap ℤ (twistBModuleMap ℤ (incl α) j))) := by
  refine isInternal_submodule_of_addEquiv _ _ (twistBEquiv ℤ V j).toAddEquiv (fun α x ↦ ?_) hsum
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨twistBEquiv ℤ (W α) j w, ?_⟩
    change (incl α) (twistBEquiv ℤ (W α) j w) = (twistBEquiv ℤ V j) x
    rw [← twistBEquiv_map ℤ (incl α) j w]
    exact congrArg (twistBEquiv ℤ V j) hw
  · rintro ⟨w, hw⟩
    refine ⟨(twistBEquiv ℤ (W α) j).symm w, (twistBEquiv ℤ V j).injective ?_⟩
    change (twistBEquiv ℤ V j) (twistBModuleMap ℤ (incl α) j ((twistBEquiv ℤ (W α) j).symm w)) =
      (twistBEquiv ℤ V j) x
    rw [twistBEquiv_map, LinearEquiv.apply_symm_apply]
    exact hw

lemma borelTwistEval_naturality {V W : GL2Mod ℤ} (f : V ⟶ W) (i : ℕ)
    (z : borelCohomology ℤ (twistBModule ℤ (trivialGL2 ℤ) (i : ℤ)) i ⊗[ℤ] gl2Cohomology ℤ V 0) :
    borelTwistEval W i ((((gl2CohomologyFunctor ℤ 0).map f).hom.lTensor _) z) =
      ((borelCohomologyFunctor ℤ i).map (twistBModuleMap ℤ f (i : ℤ))).hom
        (borelTwistEval V i z) := by
  let f₀ : gl2Cohomology ℤ V 0 →ₗ[ℤ] gl2Cohomology ℤ W 0 := ((gl2CohomologyFunctor ℤ 0).map f).hom
  let fᵢ : borelCohomology ℤ (twistBModule ℤ V (i : ℤ)) i →ₗ[ℤ]
      borelCohomology ℤ (twistBModule ℤ W (i : ℤ)) i :=
    ((borelCohomologyFunctor ℤ i).map (twistBModuleMap ℤ f (i : ℤ))).hom
  change borelTwistEval W i (f₀.lTensor _ z) = fᵢ (borelTwistEval V i z)
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | tmul c a =>
    rw [LinearMap.lTensor_tmul, borelTwistEval_tmul, borelTwistEval_tmul]
    have hg : gl2H0ToHom W (f₀ a) = gl2H0ToHom V a ≫ f := gl2H0ToHom_comp f a
    rw [hg, twistBModuleMap_comp]
    dsimp only [fᵢ]
    rw [Functor.map_comp]
    rfl

lemma borelTwistEval_surjective_of_directSum {ι : Type} [DecidableEq ι]
    {V : GL2Mod ℤ} {W : ι → GL2Mod ℤ} (incl : ∀ α, W α ⟶ V)
    (hinj : ∀ α, Function.Injective (toGL2LinearMap ℤ (incl α)))
    (hsum : DirectSum.IsInternal (fun α ↦ LinearMap.range (toGL2LinearMap ℤ (incl α))))
    (hW : ∀ α, IsGoodFiniteIntModule (W α)) (i : ℕ) :
    Function.Surjective (borelTwistEval V i) := by
  intro y
  obtain ⟨s, u, rfl⟩ := borelCohomology_directSum_decomp (twistBModule ℤ V (i : ℤ))
    (fun α ↦ twistBModule ℤ (W α) (i : ℤ)) (fun α ↦ twistBModuleMap ℤ (incl α) (i : ℤ))
    (fun α ↦ twistBModule_map_injective (incl α) (hinj α) (i : ℤ))
    (twistBModule_isInternal_range incl hsum (i : ℤ)) i y
  choose z hz using fun α ↦ borelTwistEval_surjective_of_isGoodFiniteIntModule (hW α) i (u α)
  let fGL : ∀ α, gl2Cohomology ℤ (W α) 0 →ₗ[ℤ] gl2Cohomology ℤ V 0 :=
    fun α ↦ ((gl2CohomologyFunctor ℤ 0).map (incl α)).hom
  refine ⟨∑ α ∈ s, (fGL α).lTensor _ (z α), ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    change borelTwistEval V i ((((gl2CohomologyFunctor ℤ 0).map (incl α)).hom.lTensor _) (z α)) = _
    rw [borelTwistEval_naturality, hz]

/-- For every good `ℤ`-module `V` (`IsGoodIntModule V`) and every `i : ℕ`, the canonical evaluation
map `Hⁱ(B, ℤ(i)) ⊗_ℤ H⁰(GL₂, V) → Hⁱ(B, V(i))` is surjective. -/
theorem borelTwistEval_surjective_of_isGoodIntModule {V : GL2Mod ℤ}
    (hV : IsGoodIntModule V) (i : ℕ) :
    Function.Surjective (borelTwistEval V i) := by
  classical
  obtain ⟨_, ι, _, W, incl, hinj, hsum, hW⟩ := hV
  exact borelTwistEval_surjective_of_directSum incl hinj hsum hW i

/-- **BS2 Corollary 7.9(1)**: for any `GL₂`-module morphism `ι : S₁ ⟶ S₂` into a good `ℤ`-module
`S₂` with a unit `unit₁ : ℤ ⟶ S₁` and invariant multiplication `mulL : H⁰(GL₂, S₂) →+ (S₂ ⟶ S₂)`
satisfying `unit₁ ≫ ι ≫ mulL a = gl2H0ToHom S₂ a`, the cup-product map
`Hⁱ(B, S₁(i)) ⊗_ℤ H⁰(GL₂, S₂) → Hⁱ(B, S₂(i))` is surjective for all `i ≥ 0`. -/
theorem borelCup_surjective {S₁ S₂ : GL2Mod ℤ} (hS₂ : IsGoodIntModule S₂)
    (ι : S₁ ⟶ S₂) (unit₁ : trivialGL2 ℤ ⟶ S₁)
    (mulL : gl2Cohomology ℤ S₂ 0 →+ (S₂ ⟶ S₂))
    (hunit : ∀ a : gl2Cohomology ℤ S₂ 0, unit₁ ≫ ι ≫ mulL a = gl2H0ToHom S₂ a)
    (i : ℕ) :
    Function.Surjective (borelCupMap ι mulL i) := by
  let uMap : borelCohomology ℤ (twistBModule ℤ (trivialGL2 ℤ) (i : ℤ)) i →ₗ[ℤ]
      borelCohomology ℤ (twistBModule ℤ S₁ (i : ℤ)) i :=
    ((borelCohomologyFunctor ℤ i).map (twistBModuleMap ℤ unit₁ (i : ℤ))).hom
  have hcomp : ∀ z, borelCupMap ι mulL i (uMap.rTensor (gl2Cohomology ℤ S₂ 0) z) =
      borelTwistEval S₂ i z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul c a =>
      rw [LinearMap.rTensor_tmul, borelCupMap_tmul, borelTwistEval_tmul]
      dsimp only [uMap]
      erw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp,
        ← twistBModuleMap_comp, hunit a]
      rfl
  intro y
  obtain ⟨z, rfl⟩ := borelTwistEval_surjective_of_isGoodIntModule hS₂ i y
  exact ⟨uMap.rTensor (gl2Cohomology ℤ S₂ 0) z, hcomp z⟩

end BorelCupSurjectionHelper

end RationalGL2
