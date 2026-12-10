module

public import Lib.General.Groups.RationalGL2.NormalizedUnipotentComplex
import Lib.General.Groups.RationalGL2.BorelNormComparison
import Mathlib.Tactic.Lemma

/-!
# Torus weight spaces on `C̄•(U, M)` and finite generation of `Hⁱ(B_ℤ, M)`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

section WeightDecompositionAndFiniteness

/-- Basis element `y ⊗ ⋯ ⊗ y` (i.e. `single 0 1` repeated `j` times) tensored with `m ∈ M` in
`C̄ʲ(U, M)`. -/
noncomputable def normUCochainsRepeatY (M : BMod R) : (j : ℕ) → M →ₗ[R] normUCochains R M j
  | 0 => LinearMap.id
  | j + 1 =>
    (TensorProduct.mk R (normUCochains R M j) (ouPos R)).flip (Finsupp.single 0 (1 : R)) ∘ₗ
      normUCochainsRepeatY M j

lemma torusWeight_zero : torusWeight.{u} 0 0 = 1 := by
  simp [torusWeight, ← ofAdd_zero]

lemma torusWeight_add (a₁ b₁ a₂ b₂ : ℤ) :
    torusWeight.{u} (a₁ + a₂) (b₁ + b₂) = torusWeight.{u} a₁ b₁ * torusWeight.{u} a₂ b₂ := by
  simp only [torusWeight, Finsupp.single_add, ← ofAdd_add]
  congr 1; abel

lemma torusWeight_injective {a₁ b₁ a₂ b₂ : ℤ}
    (h : torusWeight.{u} a₁ b₁ = torusWeight.{u} a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h' := congrArg Multiplicative.toAdd h
  simp only [torusWeight, toAdd_ofAdd] at h'
  exact ⟨by simpa using DFunLike.congr_fun h' (ULift.up 0),
    by simpa using DFunLike.congr_fun h' (ULift.up 1)⟩

noncomputable abbrev bResT (M : BMod R) : TauCeti.Comodule R (OT R) M :=
  ((resT R).obj M).instComodule

noncomputable def tWeightSpace {X : Type u} [AddCommGroup X] {mX : Module R X}
    (hX : TauCeti.Comodule R (OT R) X) (a b : ℤ) : Submodule R X :=
  letI := mX
  letI := hX
  LinearMap.eqLocus (TauCeti.Comodule.coact (R := R) (C := OT R))
    ((TensorProduct.mk R X (OT R)).flip (MonoidAlgebra.single (torusWeight.{u} a b) (1 : R)))

lemma mem_tWeightSpace {X : Type u} [AddCommGroup X] {mX : Module R X}
    (hX : TauCeti.Comodule R (OT R) X) {a b : ℤ} {x : X} :
    x ∈ tWeightSpace R hX a b ↔
      letI := mX
      letI := hX
      TauCeti.Comodule.coact (R := R) (C := OT R) x =
        x ⊗ₜ[R] MonoidAlgebra.single (torusWeight.{u} a b) (1 : R) :=
  LinearMap.mem_eqLocus

lemma mem_borelWeightSpace (M : BMod R) {a b : ℤ} {x : M} :
    x ∈ borelWeightSpace R M a b ↔
      x ∈ tWeightSpace R (bResT R M) a b :=
  (TauCeti.Comodule.mem_weightSpace (R := R) (V := (resT R).obj M) (g := torusWeight.{u} a b)
    (v := (x : (resT R).obj M))).trans (mem_tWeightSpace R (bResT R M)).symm

lemma tWeightSpace_tmul {X Y : Type u} [AddCommGroup X] {mX : Module R X}
    {hX : TauCeti.Comodule R (OT R) X} [AddCommGroup Y] {mY : Module R Y}
    {hY : TauCeti.Comodule R (OT R) Y}
    {a₁ b₁ a₂ b₂ : ℤ} {x : X} {y : Y}
    (hx : x ∈ tWeightSpace R hX a₁ b₁) (hy : y ∈ tWeightSpace R hY a₂ b₂) :
    letI := mX; letI := mY
    x ⊗ₜ[R] y ∈ tWeightSpace R (TauCeti.Comodule.tensor R (OT R) X Y) (a₁ + a₂) (b₁ + b₂) := by
  let _ := mX; let _ := mY; let _ := hX; let _ := hY
  rw [mem_tWeightSpace] at hx hy ⊢
  rw [TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul, hx, hy]
  simp [TauCeti.Comodule.tensorCombine_tmul_tmul, MonoidAlgebra.single_mul_single, torusWeight_add]

lemma tWeightSpace_tmul_normU (M : BMod R) (n : ℕ) {a₁ b₁ a₂ b₂ : ℤ}
    {x : normUCochains R M n} {y : ouPos R}
    (hx : x ∈ tWeightSpace R (normUCochainsTComodule R M n) a₁ b₁)
    (hy : y ∈ tWeightSpace R (ouPosTComodule R) a₂ b₂) :
    (x ⊗ₜ[R] y : normUCochains R M (n + 1)) ∈
      tWeightSpace R (normUCochainsTComodule R M (n + 1)) (a₁ + a₂) (b₁ + b₂) :=
  tWeightSpace_tmul R hx hy

lemma mem_fixedSubcomodule_normU (M : BMod R) (i : ℕ) (x : normUCochains R M i) :
    letI := normUCochainsTComodule R M i
    x ∈ TauCeti.Comodule.fixedSubcomodule R (OT R) (normUCochains R M i) ↔
      x ∈ tWeightSpace R (normUCochainsTComodule R M i) 0 0 := by
  let _ := normUCochainsTComodule R M i
  simp [TauCeti.Comodule.mem_fixedSubcomodule, mem_tWeightSpace, torusWeight_zero,
    MonoidAlgebra.one_def]

lemma bToT_weightChar (a b : ℤ) :
    (bToT R).hom (weightChar R a b : OB R) = MonoidAlgebra.single (torusWeight.{u} a b) (1 : R) := by
  let eT : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ) →* Units (OT R) :=
    { toFun := fun g ↦ ⟨MonoidAlgebra.single g 1, MonoidAlgebra.single g⁻¹ 1,
        by simp [MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def],
        by simp [MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def]⟩
      map_one' := Units.ext (by simp [MonoidAlgebra.one_def])
      map_mul' := fun g₁ g₂ ↦ Units.ext (by simp [MonoidAlgebra.single_mul_single]) }
  have heT : ∀ g : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ),
      ((eT g : Units (OT R)) : OT R) = MonoidAlgebra.single g (1 : R) := fun _ ↦ rfl
  have hdiag (i : Fin 2) : (bToT R).hom (borelEntry R i i) =
      MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (ULift.up i) (1 : ℤ))) (1 : R) := by
    have hcomp := congrArg (fun f ↦ f.hom (matEntry R i i))
      (TauCeti.GeneralLinear.UpperTriangular.coordinateMap_comp_diagonalTorusCoordinateMap R 2)
    dsimp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply] at hcomp
    change (bToT R).hom (borelEntry R i i) = _ at hcomp
    rw [hcomp, matEntry, TauCeti.GeneralLinear.genericMatrix_apply]
    simpa using TauCeti.GeneralLinear.diagonalTorusCoordinateMap_X (R := R) (N := 2) i i
  let φ : GroupLike R (OB R) →* Units (OT R) :=
    (Units.map (bToT R).hom.toMonoidHom).comp (GroupLike.toUnits (R := R) (A := OB R))
  have h0 : φ (borelDiagGroupLike R 0) = eT (torusWeight.{u} 1 0) :=
    Units.ext (by change (bToT R).hom (borelEntry R 0 0) = _; rw [hdiag 0, heT]; simp [torusWeight])
  have h1 : φ (borelDiagGroupLike R 1) = eT (torusWeight.{u} 0 1) :=
    Units.ext (by change (bToT R).hom (borelEntry R 1 1) = _; rw [hdiag 1, heT]; simp [torusWeight])
  change ((φ (weightChar R a b) : Units (OT R)) : OT R) = _
  rw [weightChar, map_mul, map_zpow, map_zpow, h0, h1, ← map_zpow, ← map_zpow, ← map_mul, heT]
  congr 1
  apply Multiplicative.toAdd.injective
  ext i; fin_cases i <;> simp [torusWeight]

lemma bToU_weightChar (a b : ℤ) :
    (bToU R).hom (weightChar R a b : OB R) = (1 : OU R) := by
  have hdiag (i : Fin 2) : (bToU R).hom (borelEntry R i i) = (1 : OU R) := by
    have hmem : matEntry R i i - 1 ∈
        TauCeti.GeneralLinear.weightUnipotentDefiningHopfIdeal R
          TauCeti.GeneralLinear.Borel.weights := by
      rw [← TauCeti.HopfIdeal.mem_toIdeal,
        TauCeti.GeneralLinear.weightUnipotentDefiningHopfIdeal_toIdeal]
      exact Ideal.subset_span ((TauCeti.GeneralLinear.mem_weightUnipotentRelationSet_iff R _ _).mpr
        ⟨i, i, le_rfl, by simp [matEntry]⟩)
    rw [← TauCeti.GeneralLinear.Dynamic.weightUnipotentInParabolicHopfIdeal_comapOfSurjective R
      TauCeti.GeneralLinear.Borel.weights] at hmem
    have hmem' : borelEntry R i i - 1 ∈
        TauCeti.GeneralLinear.Dynamic.weightUnipotentInParabolicHopfIdeal R
          TauCeti.GeneralLinear.Borel.weights := by
      simpa [borelEntry, gl2ToB, matEntry] using hmem
    exact sub_eq_zero.mp ((_root_.CommHopfAlgCat.mkQuotient_eq_zero_iff (OB R) _ _).mpr hmem')
  let φ : GroupLike R (OB R) →* Units (OU R) :=
    (Units.map (bToU R).hom.toMonoidHom).comp (GroupLike.toUnits (R := R) (A := OB R))
  have hi (i : Fin 2) : φ (borelDiagGroupLike R i) = 1 :=
    Units.ext (by change (bToU R).hom (borelEntry R i i) = 1; exact hdiag i)
  change ((φ (weightChar R a b) : Units (OU R)) : OU R) = 1
  rw [weightChar, map_mul, map_zpow, map_zpow, hi 0, hi 1, one_zpow, one_zpow, mul_one, Units.val_one]

lemma ouPos_single_mem_tWeightSpace (k : ℕ) :
    Finsupp.single k (1 : R) ∈ tWeightSpace R (ouPosTComodule R) (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) := by
  rw [mem_tWeightSpace]
  dsimp [TauCeti.Comodule.coact, ouPosTComodule, ouPosTCoact]
  simp

lemma ouPos_tensorComponent_mem_tWeightSpace
    {X : Type u} [AddCommGroup X] {mX : Module R X} (hX : TauCeti.Comodule R (OT R) X)
    {a b : ℤ} (n : ℕ) {z : @TensorProduct R _ X (ouPos R) _ _ mX _}
    (hz : letI := mX; letI := ouPosTComodule R
      z ∈ tWeightSpace R (TauCeti.Comodule.tensor R (OT R) X (ouPos R)) a b) :
    letI := mX
    LinearMap.tensorComponent (Finsupp.lapply n) z ∈
      tWeightSpace R hX (a + (n + 1 : ℕ)) (b - (n + 1 : ℕ)) := by
  let _ := mX
  let _ := hX
  let _ := ouPosTComodule R
  let _ := TauCeti.Comodule.tensor R (OT R) X (ouPos R)
  set w := torusWeight.{u} (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)
  let p : (X ⊗[R] ouPos R) →ₗ[R] X := LinearMap.tensorComponent (Finsupp.lapply n)
  let mulW : OT R →ₗ[R] OT R :=
    LinearMap.mul' R (OT R) ∘ₗ (TensorProduct.mk R (OT R) (OT R)).flip (MonoidAlgebra.single w (1 : R))
  let mulWInv : OT R →ₗ[R] OT R :=
    LinearMap.mul' R (OT R) ∘ₗ (TensorProduct.mk R (OT R) (OT R)).flip (MonoidAlgebra.single w⁻¹ (1 : R))
  have hcomm (y : X ⊗[R] ouPos R) :
      p.rTensor (OT R) (TauCeti.Comodule.coact (R := R) (C := OT R) y) =
        mulW.lTensor X (TauCeti.Comodule.coact (R := R) (C := OT R) (p y)) := by
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul x f =>
      induction f using Finsupp.induction with
      | zero => simp
      | single_add j r f _ _ hf =>
        simp only [TensorProduct.tmul_add, map_add, hf]
        congr 1
        rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, TensorProduct.tmul_smul,
          map_smul, map_smul, map_smul, map_smul, map_smul]
        congr 1
        rw [TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul,
          (mem_tWeightSpace R (ouPosTComodule R)).mp (ouPos_single_mem_tWeightSpace R j)]
        by_cases hjn : j = n
        · subst hjn
          have hp1 : p (x ⊗ₜ[R] Finsupp.single j (1 : R)) = x := by simp [p]
          rw [hp1]
          generalize TauCeti.Comodule.coact (R := R) (C := OT R) x = cx
          induction cx using TensorProduct.inductionOn with
          | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
          | tmul x' c =>
            simp only [TauCeti.Comodule.tensorCombine_tmul_tmul, LinearMap.rTensor_tmul, p,
              LinearMap.tensorComponent_tmul, Finsupp.lapply_apply, Finsupp.single_eq_same,
              one_smul, LinearMap.lTensor_tmul, mulW, LinearMap.comp_apply, LinearMap.flip_apply,
              TensorProduct.mk_apply, LinearMap.mul'_apply]
            dsimp only [w]
        · have hp0 : p (x ⊗ₜ[R] Finsupp.single j (1 : R)) = 0 := by simp [p, hjn]
          rw [hp0, map_zero, map_zero]
          generalize TauCeti.Comodule.coact (R := R) (C := OT R) x = cx
          induction cx using TensorProduct.inductionOn with
          | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb, add_zero]
          | tmul x' c =>
            simp [TauCeti.Comodule.tensorCombine_tmul_tmul, p, hjn]
  have hmul : mulWInv.lTensor X ∘ₗ mulW.lTensor X = LinearMap.id := by
    rw [← LinearMap.lTensor_comp]
    have hm : mulWInv ∘ₗ mulW = LinearMap.id := LinearMap.ext fun c ↦ by
      simp [mulWInv, mulW, mul_assoc, MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def]
    rw [hm, LinearMap.lTensor_id]
  have h1 := congrArg (mulWInv.lTensor X) (hcomm z)
  have hR : mulWInv.lTensor X (mulW.lTensor X (TauCeti.Comodule.coact (R := R) (C := OT R) (p z))) =
      TauCeti.Comodule.coact (R := R) (C := OT R) (p z) :=
    LinearMap.congr_fun hmul _
  rw [hR] at h1
  rw [mem_tWeightSpace] at hz ⊢
  rw [← h1, hz, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  simp only [mulWInv, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    LinearMap.mul'_apply, MonoidAlgebra.single_mul_single, mul_one]
  have hinv : torusWeight.{u} a b * w⁻¹ = torusWeight.{u} (a + (n + 1 : ℕ)) (b - (n + 1 : ℕ)) := by
    refine mul_left_cancel (a := w) ?_
    dsimp [w]
    rw [mul_left_comm, mul_inv_cancel, mul_one, ← torusWeight_add]
    congr 1 <;> omega
  rw [hinv]

lemma tensorComponent_ouPos_eq_single_zero
    {X : Type u} [AddCommGroup X] [Module R X] (z : X ⊗[R] ouPos R)
    (hz : ∀ n : ℕ, n ≠ 0 → LinearMap.tensorComponent (Finsupp.lapply n) z = 0) :
    z = LinearMap.tensorComponent (Finsupp.lapply 0) z ⊗ₜ[R] Finsupp.single 0 (1 : R) := by
  let e : X ⊗[R] (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ X) := TensorProduct.finsuppScalarRight R R X ℕ
  have he (y : X ⊗[R] (ℕ →₀ R)) (n : ℕ) : e y n = LinearMap.tensorComponent (Finsupp.lapply n) y := by
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp [ha, hb]
    | tmul x f => simp [e]
  apply e.injective
  ext n
  rw [he z n, he _ n, LinearMap.tensorComponent_tmul, Finsupp.lapply_apply, Finsupp.single_apply]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hz n hn, Ne.symm hn]

lemma normUCochains_tWeightSpace_subsingleton (M : BMod R) (i c : ℕ)
    (hwt : ∀ a : ℤ, ((i + c : ℕ) : ℤ) ≤ a → Subsingleton (borelWeightSpace R M a (-a))) :
    Subsingleton (tWeightSpace R (normUCochainsTComodule R M i) (c : ℤ) (-(c : ℤ))) := by
  induction i generalizing c with
  | zero =>
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    have h0 := hwt c (by simp)
    have hx' : x.1 ∈ borelWeightSpace R M c (-c) := (mem_borelWeightSpace R M).mpr x.2
    have hy' : y.1 ∈ borelWeightSpace R M c (-c) := (mem_borelWeightSpace R M).mpr y.2
    have heq : (⟨x.1, hx'⟩ : borelWeightSpace R M c (-c)) = ⟨y.1, hy'⟩ :=
      @Subsingleton.elim _ h0 _ _
    exact congrArg (fun (z : borelWeightSpace R M c (-c)) ↦ (z : M)) heq
  | succ i ih =>
    refine ⟨fun z₁ z₂ ↦ Subtype.ext (sub_eq_zero.mp ?_)⟩
    have hz : z₁.1 - z₂.1 ∈ tWeightSpace R (normUCochainsTComodule R M (i + 1)) (c : ℤ) (-(c : ℤ)) :=
      Submodule.sub_mem _ z₁.2 z₂.2
    have hcomp (n : ℕ) : LinearMap.tensorComponent (Finsupp.lapply n) (z₁.1 - z₂.1) = 0 := by
      have hm := ouPos_tensorComponent_mem_tWeightSpace R (normUCochainsTComodule R M i) n hz
      rw [show (c : ℤ) + ((n + 1 : ℕ) : ℤ) = ((c + n + 1 : ℕ) : ℤ) by omega,
        show -(c : ℤ) - ((n + 1 : ℕ) : ℤ) = -((c + n + 1 : ℕ) : ℤ) by omega] at hm
      have h0 := ih (c + n + 1) (fun a ha ↦ hwt a (by omega))
      exact congrArg Subtype.val (@Subsingleton.elim _ h0 ⟨_, hm⟩ 0)
    exact (tensorComponent_ouPos_eq_single_zero R (z₁.1 - z₂.1) (fun n _ ↦ hcomp n)).trans
      (by simp [hcomp 0])

private lemma normUCochainsTInv_finite_aux (M : BMod ℤ) [Module.Finite ℤ M] (A : ℕ)
    (hA : ∀ a : ℤ, (A : ℤ) < a → Subsingleton (borelWeightSpace ℤ M a (-a))) (i c : ℕ) :
    Module.Finite ℤ (tWeightSpace ℤ (normUCochainsTComodule ℤ M i) (c : ℤ) (-(c : ℤ))) := by
  induction i generalizing c with
  | zero =>
    change Module.Finite ℤ (tWeightSpace ℤ (normUCochainsTComodule ℤ M 0) (c : ℤ) (-(c : ℤ)))
    infer_instance
  | succ i ih =>
    let F (n : Fin (A + 1)) :=
      tWeightSpace ℤ (normUCochainsTComodule ℤ M i) ((c + n.1 + 1 : ℕ) : ℤ) (-((c + n.1 + 1 : ℕ) : ℤ))
    let _ (n : Fin (A + 1)) : Module.Finite ℤ (F n) := ih (c + n.1 + 1)
    let φ : tWeightSpace ℤ (normUCochainsTComodule ℤ M (i + 1)) (c : ℤ) (-(c : ℤ)) →ₗ[ℤ]
        (∀ n : Fin (A + 1), F n) :=
      { toFun := fun z n ↦ ⟨LinearMap.tensorComponent (Finsupp.lapply n.1) z.1, by
          have hm := ouPos_tensorComponent_mem_tWeightSpace ℤ (normUCochainsTComodule ℤ M i) n.1 z.2
          rwa [show (c : ℤ) + ((n.1 + 1 : ℕ) : ℤ) = ((c + n.1 + 1 : ℕ) : ℤ) by omega,
            show -(c : ℤ) - ((n.1 + 1 : ℕ) : ℤ) = -((c + n.1 + 1 : ℕ) : ℤ) by omega] at hm⟩
        map_add' := fun z₁ z₂ ↦ by ext n; simp
        map_smul' := fun r z ↦ by ext n; simp }
    have hφ : Function.Injective φ := by
      intro z₁ z₂ h
      apply Subtype.ext; apply sub_eq_zero.mp
      have hz : z₁.1 - z₂.1 ∈ tWeightSpace ℤ (normUCochainsTComodule ℤ M (i + 1)) (c : ℤ) (-(c : ℤ)) :=
        Submodule.sub_mem _ z₁.2 z₂.2
      have hcomp (n : ℕ) : LinearMap.tensorComponent (Finsupp.lapply n) (z₁.1 - z₂.1) = 0 := by
        by_cases hn : n < A + 1
        · have hn' := congrArg (fun f : ∀ m : Fin (A + 1), F m ↦ (f ⟨n, hn⟩).1) h
          dsimp [φ] at hn'
          rw [map_sub, sub_eq_zero]; exact hn'
        · have hm := ouPos_tensorComponent_mem_tWeightSpace ℤ (normUCochainsTComodule ℤ M i) n hz
          rw [show (c : ℤ) + ((n + 1 : ℕ) : ℤ) = ((c + n + 1 : ℕ) : ℤ) by omega,
            show -(c : ℤ) - ((n + 1 : ℕ) : ℤ) = -((c + n + 1 : ℕ) : ℤ) by omega] at hm
          have hsub := normUCochains_tWeightSpace_subsingleton ℤ M i (c + n + 1)
            (fun a ha ↦ hA a (by omega))
          exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨_, hm⟩ 0)
      exact (tensorComponent_ouPos_eq_single_zero ℤ (z₁.1 - z₂.1) (fun n _ ↦ hcomp n)).trans
        (by simp [hcomp 0])
    exact Module.Finite.of_injective φ hφ

/-- `normUCochainsTInv ℤ M i` is finitely generated over `ℤ` whenever `M` is finitely generated
over `ℤ` (from `finite_nonzero_borelWeightSpaces`). -/
theorem normUCochainsTInv_finite_of_finite_int (M : BMod ℤ) [Module.Finite ℤ M] (i : ℕ) :
    Module.Finite ℤ (normUCochainsTInv ℤ M i) := by
  let S := (finite_nonzero_borelWeightSpaces ℤ M).toFinset
  let A : ℕ := (S.image (fun p : ℤ × ℤ ↦ p.1.toNat)).sup id
  have hA : ∀ a : ℤ, (A : ℤ) < a → Subsingleton (borelWeightSpace ℤ M a (-a)) := by
    intro a ha
    refine ⟨fun x y ↦ Subtype.ext (sub_eq_zero.mp ?_)⟩
    by_contra hne
    have hbot : borelWeightSpace ℤ M a (-a) ≠ ⊥ :=
      (Submodule.ne_bot_iff _).mpr ⟨x.1 - y.1, Submodule.sub_mem _ x.2 y.2, hne⟩
    have hmem : (a, -a) ∈ S := (Set.Finite.mem_toFinset _).mpr hbot
    have hle : a.toNat ≤ A := Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hmem)
    omega
  have _ : Module.Finite ℤ (tWeightSpace ℤ (normUCochainsTComodule ℤ M i) 0 0) :=
    normUCochainsTInv_finite_aux M A hA i 0
  let e : normUCochainsTInv ℤ M i ≃+ tWeightSpace ℤ (normUCochainsTComodule ℤ M i) 0 0 :=
    { toFun := fun x ↦ ⟨x.1, (mem_fixedSubcomodule_normU ℤ M i x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (mem_fixedSubcomodule_normU ℤ M i x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact Module.Finite.equiv e.toIntLinearEquiv.symm

/-- For any finitely generated `B_ℤ`-module `M`, the rational cohomology `Hⁱ(B_ℤ, M)` is finitely
generated over `ℤ` (`BS2` L641/L670). -/
theorem borelCohomology_finite_of_finite_int (M : BMod ℤ) [Module.Finite ℤ M] (i : ℕ) :
    Module.Finite ℤ (borelCohomology ℤ M i) := by
  let C := normUCochainComplexTInv ℤ M
  let _ : Module.Finite ℤ (C.X i) := by
    let _ := normUCochainsTInv_finite_of_finite_int M i
    exact Module.Finite.equiv
      ({ toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
         map_add' := fun _ _ ↦ rfl } : normUCochainsTInv ℤ M i ≃+ C.X i).toIntLinearEquiv
  have hcy : Function.Injective (C.iCycles i).hom :=
    (ModuleCat.mono_iff_injective (C.iCycles i)).mp inferInstance
  let _ : Module.Finite ℤ (C.cycles i) := Module.Finite.of_injective (C.iCycles i).hom hcy
  have hpi : Function.Surjective (C.homologyπ i).hom :=
    (ModuleCat.epi_iff_surjective (C.homologyπ i)).mp inferInstance
  let _ : Module.Finite ℤ (C.homology i) := Module.Finite.of_surjective (C.homologyπ i).hom hpi
  exact Module.Finite.equiv (borelCohomologyIsoNormU ℤ M i).symm.toLinearEquiv


end WeightDecompositionAndFiniteness

end RationalGL2
