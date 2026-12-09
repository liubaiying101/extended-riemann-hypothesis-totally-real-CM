module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.FieldComplexDet
import Mathlib.Tactic.Lemma

/-!
# Naturality of `complexDetIso` under Isomorphisms of Bounded Complexes (Link 6)

Defines `BoundedComplexEquiv C₁ C₂`, the induced equivalences on `Z^k`, `B^k`, `H^k`, `detLine`,
`evenTensor`, and `oddTensor`, and proves `fieldShortExactDetIso_naturality` and
`degreeDetIso_naturality`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- Linear equivalence induced by an equality of objects in `ModuleCat.{0} R`. -/
def castModR {R : Type} [CommRing R] {M N : ModuleCat.{0} R} (h : M = N) : M ≃ₗ[R] N :=
  (CategoryTheory.eqToIso h).toLinearEquiv

/-- Linear equivalence `M ≃ₗ[R] N` from `ModuleCat.of R M = N`. -/
def castFromOfR {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {N : ModuleCat.{0} R}
    (h : ModuleCat.of R M = N) : M ≃ₗ[R] N where
  toFun := castModR h
  invFun := (castModR h).symm
  left_inv := (castModR h).left_inv
  right_inv := (castModR h).right_inv
  map_add' := (castModR h).map_add'
  map_smul' := (castModR h).map_smul'

lemma castModR_eq_cast {R : Type} [CommRing R] {M N : ModuleCat.{0} R} (h : M = N) (x : M) :
    castModR h x = cast (congrArg (fun X : ModuleCat.{0} R ↦ (X : Type)) h) x := by
  subst h; rfl

lemma castFromOfR_eq_cast {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {N : ModuleCat.{0} R} (h : ModuleCat.of R M = N) (x : M) :
    castFromOfR h x = cast (congrArg (fun X : ModuleCat.{0} R ↦ (X : Type)) h) x :=
  castModR_eq_cast h x

lemma castModR_trans_cancel {R : Type} [CommRing R] {M N : ModuleCat.{0} R}
    (h : M = N) (x : M) : castModR h.symm (castModR h x) = x := by
  subst h; simp [castModR]

lemma evenTensorVec_succ_even {R : Type} [CommRing R] {F : ℕ → Type}
    [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)] (v : ∀ k, F k) {k : ℕ} (hk : Even k) :
    evenTensorVec R v (k + 1) =
      castFromOfR (by dsimp only [evenTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm)
        (evenTensorVec R v k ⊗ₜ[R] v k) := by
  dsimp only [evenTensorVec]; simp only [hk, ↓reduceDIte]
  exact (castFromOfR_eq_cast _ _).symm

lemma evenTensorVec_succ_not_even {R : Type} [CommRing R] {F : ℕ → Type}
    [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)] (v : ∀ k, F k) {k : ℕ} (hk : ¬ Even k) :
    evenTensorVec R v (k + 1) =
      castModR (by dsimp only [evenTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hk).symm)
        (evenTensorVec R v k) := by
  dsimp only [evenTensorVec]; simp only [hk, ↓reduceDIte]
  exact (castModR_eq_cast _ _).symm

lemma oddTensorVec_succ_odd {R : Type} [CommRing R] {F : ℕ → Type}
    [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)] (v : ∀ k, F k) {k : ℕ} (hk : Odd k) :
    oddTensorVec R v (k + 1) =
      castFromOfR (by dsimp only [oddTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm)
        (oddTensorVec R v k ⊗ₜ[R] v k) := by
  dsimp only [oddTensorVec]; simp only [hk, ↓reduceDIte]
  exact (castFromOfR_eq_cast _ _).symm

lemma oddTensorVec_succ_not_odd {R : Type} [CommRing R] {F : ℕ → Type}
    [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)] (v : ∀ k, F k) {k : ℕ} (hk : ¬ Odd k) :
    oddTensorVec R v (k + 1) =
      castModR (by dsimp only [oddTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hk).symm)
        (oddTensorVec R v k) := by
  dsimp only [oddTensorVec]; simp only [hk, ↓reduceDIte]
  exact (castModR_eq_cast _ _).symm

/-! ### 1. Isomorphisms of Bounded Complexes -/

/-- An isomorphism of bounded cochain complexes over a commutative ring `R`. -/
structure BoundedComplexEquiv {R : Type} [CommRing R] {N : ℕ}
    (C₁ C₂ : BoundedComplex R N) where
  objEquiv : ∀ k, C₁.obj k ≃ₗ[R] C₂.obj k
  comm_d : ∀ k x, C₂.d k (objEquiv k x) = objEquiv (k + 1) (C₁.d k x)

namespace BoundedComplexEquiv

variable {R : Type} [CommRing R] {N : ℕ} {C₁ C₂ : BoundedComplex R N}
  (e : BoundedComplexEquiv C₁ C₂)

/-- Induced equivalence on cocycles `Z^k`. -/
def zEquiv (k : ℕ) : C₁.Z k ≃ₗ[R] C₂.Z k :=
  (e.objEquiv k).submoduleMap (C₁.Z k) |>.trans <|
    LinearEquiv.ofEq _ _ (by
      ext y
      simp only [Submodule.mem_map, BoundedComplex.Z, LinearMap.mem_ker, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [e.comm_d, hx, map_zero]
      · intro hy
        refine ⟨(e.objEquiv k).symm y, ?_, (e.objEquiv k).apply_symm_apply y⟩
        apply (e.objEquiv (k + 1)).injective
        rw [← e.comm_d, (e.objEquiv k).apply_symm_apply, hy, map_zero])

/-- Induced equivalence on coboundaries `B^k`. -/
def bEquiv (k : ℕ) : C₁.B k ≃ₗ[R] C₂.B k :=
  (e.objEquiv k).submoduleMap (C₁.B k) |>.trans <|
    LinearEquiv.ofEq _ _ (by
      cases k with
      | zero => simp [BoundedComplex.B]
      | succ k =>
        ext y
        simp only [Submodule.mem_map, BoundedComplex.B, LinearMap.mem_range, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact ⟨e.objEquiv k x, e.comm_d k x⟩
        · rintro ⟨x, rfl⟩
          refine ⟨C₁.d k ((e.objEquiv k).symm x), ⟨_, rfl⟩, ?_⟩
          rw [← e.comm_d, (e.objEquiv k).apply_symm_apply])

/-- Induced equivalence on cohomology `H^k`. -/
def hEquiv (k : ℕ) : C₁.H k ≃ₗ[R] C₂.H k :=
  Submodule.Quotient.equiv (C₁.BInZ k) (C₂.BInZ k) (e.zEquiv k) (by
    have hEq : (C₁.B k).map (e.objEquiv k).toLinearMap = C₂.B k := by
      cases k with
      | zero => simp [BoundedComplex.B]
      | succ k =>
        ext y; simp only [Submodule.mem_map, BoundedComplex.B, LinearMap.mem_range, LinearEquiv.coe_coe]
        exact ⟨fun ⟨_, ⟨x, rfl⟩, h⟩ ↦ ⟨e.objEquiv k x, h ▸ e.comm_d k x⟩,
          fun ⟨x, h⟩ ↦ ⟨C₁.d k ((e.objEquiv k).symm x), ⟨_, rfl⟩, by
            rw [← e.comm_d, (e.objEquiv k).apply_symm_apply, h]⟩⟩
    ext z
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, BoundedComplex.BInZ]
    constructor
    · rintro ⟨z₁, hz₁, rfl⟩
      rw [← hEq]; exact ⟨z₁.1, hz₁, rfl⟩
    · intro hz
      refine ⟨(e.zEquiv k).symm z, ?_, (e.zEquiv k).apply_symm_apply z⟩
      rw [← hEq] at hz
      obtain ⟨b, hb, hbe⟩ := hz
      have hval : ((e.zEquiv k).symm z).1 = b := (e.objEquiv k).injective (by
        have := congrArg Subtype.val ((e.zEquiv k).apply_symm_apply z)
        exact this.trans hbe.symm)
      rwa [hval])

@[simp]
lemma hEquiv_mk (k : ℕ) (z : C₁.Z k) :
    e.hEquiv k ((C₁.BInZ k).mkQ z) = (C₂.BInZ k).mkQ (e.zEquiv k z) := rfl

end BoundedComplexEquiv

/-! ### 2. Functoriality of `detLine`, `evenTensor`, `oddTensor`, and `degreeDetIso` -/

/-- Exterior power linear equivalence induced by `e : M ≃ₗ[R] N`. -/
def exteriorPowerMapEquiv {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (r : ℕ) :
    (⋀[R]^r M) ≃ₗ[R] (⋀[R]^r N) :=
  LinearEquiv.ofLinearMap (exteriorPower.map r e.toLinearMap) (exteriorPower.map r e.symm.toLinearMap)
    (LinearMap.ext_on_range (exteriorPower.ιMulti_span R r N) fun v ↦ by
      simp [exteriorPower.map_apply_ιMulti, Function.comp_def])
    (LinearMap.ext_on_range (exteriorPower.ιMulti_span R r M) fun v ↦ by
      simp [exteriorPower.map_apply_ιMulti, Function.comp_def])

/-- Induced linear equivalence `detLine K M ≃ₗ[K] detLine K N` from `e : M ≃ₗ[K] N`. -/
def detLineEquiv {K M N : Type} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) :
    detLine K M ≃ₗ[K] detLine K N :=
  (exteriorPowerMapEquiv e (Module.finrank K M)).trans
    (exteriorPowerCongr K N e.finrank_eq)

@[simp]
lemma detLineEquiv_ιMulti {K M N : Type} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) (v : Fin (Module.finrank K M) → M) :
    detLineEquiv e (exteriorPower.ιMulti K (Module.finrank K M) v) =
      exteriorPower.ιMulti K (Module.finrank K N) (e ∘ v ∘ finCongr e.finrank_eq.symm) := by
  dsimp only [detLineEquiv, exteriorPowerMapEquiv]
  rw [LinearEquiv.trans_apply, LinearEquiv.coe_ofLinearMap, exteriorPower.map_apply_ιMulti,
    exteriorPowerCongr_ιMulti]; rfl

/-- Functoriality of `evenTensor` under degreewise equivalences `e k : F k ≃ₗ[R] G k`. -/
def evenTensorEquiv {R : Type} [CommRing R] {F G : ℕ → Type}
    [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)]
    [∀ k, AddCommGroup (G k)] [∀ k, Module R (G k)]
    (e : ∀ k, F k ≃ₗ[R] G k) :
    ∀ n, evenTensor R F n ≃ₗ[R] evenTensor R G n
  | 0 => LinearEquiv.refl R R
  | k + 1 =>
    if hk : Even k then
      (castFromOfR (by dsimp only [evenTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm)).symm.trans <|
        (TensorProduct.congr (evenTensorEquiv e k) (e k)).trans <|
          castFromOfR (by dsimp only [evenTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm)
    else
      (castModR (by dsimp only [evenTensor]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk)).trans <|
        (evenTensorEquiv e k).trans <|
          castModR (by dsimp only [evenTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hk).symm)

/-- Functoriality of `oddTensor` under degreewise equivalences `e k : F k ≃ₗ[R] G k`. -/
def oddTensorEquiv {R : Type} [CommRing R] {F G : ℕ → Type}
    [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)]
    [∀ k, AddCommGroup (G k)] [∀ k, Module R (G k)]
    (e : ∀ k, F k ≃ₗ[R] G k) :
    ∀ n, oddTensor R F n ≃ₗ[R] oddTensor R G n
  | 0 => LinearEquiv.refl R R
  | k + 1 =>
    if hk : Odd k then
      (castFromOfR (by dsimp only [oddTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm)).symm.trans <|
        (TensorProduct.congr (oddTensorEquiv e k) (e k)).trans <|
          castFromOfR (by dsimp only [oddTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm)
    else
      (castModR (by dsimp only [oddTensor]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk)).trans <|
        (oddTensorEquiv e k).trans <|
          castModR (by dsimp only [oddTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hk).symm)

lemma evenTensorEquiv_vec {R : Type} [CommRing R] {F G : ℕ → Type}
    [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)]
    [∀ k, AddCommGroup (G k)] [∀ k, Module R (G k)]
    (e : ∀ k, F k ≃ₗ[R] G k) (v : ∀ k, F k) (n : ℕ) :
    evenTensorEquiv e n (evenTensorVec R v n) = evenTensorVec R (fun k ↦ e k (v k)) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [evenTensorEquiv]
    by_cases hk : Even k
    · rw [dite_eq_left_of_eq_true (eq_true hk), evenTensorVec_succ_even v hk,
        evenTensorVec_succ_even (fun j ↦ e j (v j)) hk]
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul, ih]
    · rw [dite_eq_right_of_eq_false (eq_false hk), evenTensorVec_succ_not_even v hk,
        evenTensorVec_succ_not_even (fun j ↦ e j (v j)) hk]
      simp only [LinearEquiv.trans_apply]
      rw [castModR_trans_cancel, ih]

lemma oddTensorEquiv_vec {R : Type} [CommRing R] {F G : ℕ → Type}
    [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)]
    [∀ k, AddCommGroup (G k)] [∀ k, Module R (G k)]
    (e : ∀ k, F k ≃ₗ[R] G k) (v : ∀ k, F k) (n : ℕ) :
    oddTensorEquiv e n (oddTensorVec R v n) = oddTensorVec R (fun k ↦ e k (v k)) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [oddTensorEquiv]
    by_cases hk : Odd k
    · rw [dite_eq_left_of_eq_true (eq_true hk), oddTensorVec_succ_odd v hk,
        oddTensorVec_succ_odd (fun j ↦ e j (v j)) hk]
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul, ih]
    · rw [dite_eq_right_of_eq_false (eq_false hk), oddTensorVec_succ_not_odd v hk,
        oddTensorVec_succ_not_odd (fun j ↦ e j (v j)) hk]
      simp only [LinearEquiv.trans_apply]
      rw [castModR_trans_cancel, ih]

lemma fieldShortExactDetIso_naturality {K : Type} [Field K]
    {M₁ N₁ P₁ M₂ N₂ P₂ : Type}
    [AddCommGroup M₁] [Module K M₁] [Module.Finite K M₁]
    [AddCommGroup N₁] [Module K N₁] [Module.Finite K N₁]
    [AddCommGroup P₁] [Module K P₁] [Module.Finite K P₁]
    [AddCommGroup M₂] [Module K M₂] [Module.Finite K M₂]
    [AddCommGroup N₂] [Module K N₂] [Module.Finite K N₂]
    [AddCommGroup P₂] [Module K P₂] [Module.Finite K P₂]
    {i₁ : M₁ →ₗ[K] N₁} {q₁ : N₁ →ₗ[K] P₁}
    (hi₁ : Function.Injective i₁) (hex₁ : Function.Exact i₁ q₁) (hq₁ : Function.Surjective q₁)
    {i₂ : M₂ →ₗ[K] N₂} {q₂ : N₂ →ₗ[K] P₂}
    (hi₂ : Function.Injective i₂) (hex₂ : Function.Exact i₂ q₂) (hq₂ : Function.Surjective q₂)
    (eM : M₁ ≃ₗ[K] M₂) (eN : N₁ ≃ₗ[K] N₂) (eP : P₁ ≃ₗ[K] P₂)
    (hcommI : ∀ x, i₂ (eM x) = eN (i₁ x)) (hcommQ : ∀ x, q₂ (eN x) = eP (q₁ x))
    (z : detLine K M₁ ⊗[K] detLine K P₁) :
    detLineEquiv eN (fieldShortExactDetIso hi₁ hex₁ hq₁ z) =
      fieldShortExactDetIso hi₂ hex₂ hq₂
        (TensorProduct.congr (detLineEquiv eM) (detLineEquiv eP) z) := by
  have hdim₁ : Module.finrank K M₁ + Module.finrank K P₁ = Module.finrank K N₁ := by
    have hr := LinearMap.finrank_range_add_finrank_ker q₁
    rw [LinearMap.range_eq_top.mpr hq₁, finrank_top, hex₁.linearMap_ker_eq,
      LinearMap.finrank_range_of_inj hi₁] at hr; omega
  have hdim₂ : Module.finrank K M₂ + Module.finrank K P₂ = Module.finrank K N₂ := by
    rw [← eM.finrank_eq, ← eP.finrank_eq, ← eN.finrank_eq]; exact hdim₁
  let L₁ : detLine K M₁ ⊗[K] detLine K P₁ →ₗ[K] detLine K N₂ :=
    (detLineEquiv eN).toLinearMap.comp (fieldShortExactDetIso hi₁ hex₁ hq₁).toLinearMap
  let L₂ : detLine K M₁ ⊗[K] detLine K P₁ →ₗ[K] detLine K N₂ :=
    (fieldShortExactDetIso hi₂ hex₂ hq₂).toLinearMap.comp
      (TensorProduct.congr (detLineEquiv eM) (detLineEquiv eP)).toLinearMap
  change L₁ z = L₂ z
  refine LinearMap.congr_fun (TensorProduct.ext ?_) z
  refine LinearMap.ext_on_range (exteriorPower.ιMulti_span K (Module.finrank K M₁) M₁) fun v ↦ ?_
  refine LinearMap.ext_on_range (exteriorPower.ιMulti_span K (Module.finrank K P₁) P₁) fun w ↦ ?_
  change detLineEquiv eN (fieldShortExactDetIso hi₁ hex₁ hq₁
      (exteriorPower.ιMulti K _ v ⊗ₜ[K] exteriorPower.ιMulti K _ w)) =
    fieldShortExactDetIso hi₂ hex₂ hq₂ (TensorProduct.congr (detLineEquiv eM) (detLineEquiv eP)
      (exteriorPower.ιMulti K _ v ⊗ₜ[K] exteriorPower.ιMulti K _ w))
  choose wN hwN using fun j ↦ hq₁ (w j)
  have hw : w = q₁ ∘ wN := funext fun j ↦ (hwN j).symm
  rw [hw, fieldShortExactDetIso_tmul_ιMulti hi₁ hex₁ hq₁ v wN hdim₁, detLineEquiv_ιMulti,
    TensorProduct.congr_tmul, detLineEquiv_ιMulti, detLineEquiv_ιMulti]
  have hw2 : (eP ∘ (q₁ ∘ wN) ∘ finCongr eP.finrank_eq.symm) =
      q₂ ∘ (eN ∘ wN ∘ finCongr eP.finrank_eq.symm) := by
    funext j; exact (hcommQ (wN _)).symm
  rw [hw2, fieldShortExactDetIso_tmul_ιMulti hi₂ hex₂ hq₂ _ _ hdim₂]
  congr 1; funext t
  by_cases ht : t.1 < Module.finrank K M₁
  · have ht₂ : t.1 < Module.finrank K M₂ := by rw [← eM.finrank_eq]; exact ht
    have hcast₁ : finCongr hdim₁.symm (finCongr eN.finrank_eq.symm t) =
        Fin.castAdd (Module.finrank K P₁) ⟨t.1, ht⟩ := by ext; simp
    have hcast₂ : finCongr hdim₂.symm t =
        Fin.castAdd (Module.finrank K P₂) ⟨t.1, ht₂⟩ := by ext; simp
    simp only [Function.comp_apply]
    rw [hcast₁, Fin.append_left, hcast₂, Fin.append_left]
    simp only [Function.comp_apply, hcommI]; congr 2
  · let j₁ : Fin (Module.finrank K P₁) := ⟨t.1 - Module.finrank K M₁, by
      have := t.2; have := eN.finrank_eq; omega⟩
    let j₂ : Fin (Module.finrank K P₂) := ⟨t.1 - Module.finrank K M₂, by
      have := t.2; have := eM.finrank_eq; have := eP.finrank_eq; omega⟩
    have ha₁ : Fin.natAdd (Module.finrank K M₁) j₁ = finCongr hdim₁.symm (finCongr eN.finrank_eq.symm t) := by
      ext; simp [j₁]; omega
    have ha₂ : Fin.natAdd (Module.finrank K M₂) j₂ = finCongr hdim₂.symm t := by
      ext; simp [j₂]; have := eM.finrank_eq; omega
    simp only [Function.comp_apply]
    rw [← ha₁, Fin.append_right, ← ha₂, Fin.append_right]
    simp only [Function.comp_apply]; congr 2; ext; simp [j₁, j₂, eM.finrank_eq]

lemma degreeDetIso_naturality {K : Type} [Field K] {N : ℕ} {C₁ C₂ : BoundedComplex K N}
    [∀ k, Module.Finite K (C₁.obj k)] [∀ k, Module.Finite K (C₂.obj k)]
    (e : BoundedComplexEquiv C₁ C₂) (k : ℕ)
    (z : (detB C₁ k ⊗[K] detH C₁ k) ⊗[K] detB C₁ (k + 1)) :
    detLineEquiv (e.objEquiv k) (degreeDetIso C₁ k z) =
      degreeDetIso C₂ k
        (TensorProduct.congr (TensorProduct.congr (detLineEquiv (e.bEquiv k)) (detLineEquiv (e.hEquiv k)))
          (detLineEquiv (e.bEquiv (k + 1))) z) := by
  dsimp only [degreeDetIso]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  have h1 := fieldShortExactDetIso_naturality
    Subtype.val_injective (C₁.exact_Z_dToB k) (C₁.dToB_surjective k)
    Subtype.val_injective (C₂.exact_Z_dToB k) (C₂.dToB_surjective k)
    (e.zEquiv k) (e.objEquiv k) (e.bEquiv (k + 1))
    (fun _ ↦ rfl) (fun x ↦ Subtype.ext (e.comm_d k x))
  have h2 := fieldShortExactDetIso_naturality
    (C₁.BToZ_injective k) (C₁.exact_BToZ_mkQ k) (Submodule.mkQ_surjective _)
    (C₂.BToZ_injective k) (C₂.exact_BToZ_mkQ k) (Submodule.mkQ_surjective _)
    (e.bEquiv k) (e.zEquiv k) (e.hEquiv k)
    (fun _ ↦ Subtype.ext rfl) (fun x ↦ (e.hEquiv_mk k x).symm)
  rw [h1]
  congr 1
  induction z using TensorProduct.inductionOn with
  | tmul ab b1 =>
    rw [TensorProduct.congr_tmul, TensorProduct.congr_tmul, TensorProduct.congr_tmul,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.refl_apply, h2]
  | add x y hx hy =>
    rw [LinearEquiv.map_add, LinearEquiv.map_add, LinearEquiv.map_add, LinearEquiv.map_add, hx, hy]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
