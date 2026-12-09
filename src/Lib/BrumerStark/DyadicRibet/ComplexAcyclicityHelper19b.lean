module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper19
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section FullAssembly

def brTensorListCRPolyBChain (sh : MatrixShape) : List (Fin sh.s) → RPolyBChain sh
  | [] => unitRPolyBChain sh
  | v :: vs => tensorRPolyBChain (brCRPolyBChain sh v) (brTensorListCRPolyBChain sh vs)

def brTensorListDRPolyBChain (sh : MatrixShape) : List (Fin sh.s) → RPolyBChain sh
  | [] => unitRPolyBChain sh
  | v :: vs => tensorRPolyBChain (brDRPolyBChain sh v) (brTensorListDRPolyBChain sh vs)

def brTensorListRPolyBChainMap (sh : MatrixShape) :
    (l : List (Fin sh.s)) →
      RPolyBChainMap (brTensorListCRPolyBChain sh l) (brTensorListDRPolyBChain sh l)
  | [] => idRPolyBChainMap (unitRPolyBChain sh)
  | v :: vs => tensorRPolyBChainMap (brRPolyBChainMap sh v) (brTensorListRPolyBChainMap sh vs)

lemma hasAdPiBase_brTensorListD (sh : MatrixShape) (l : List (Fin sh.s)) :
    HasAdPiBase sh (brTensorListDRPolyBChain sh l) := by
  induction l with
  | nil => exact hasAdPiBase_unit sh
  | cons v vs ih => exact hasAdPiBase_tensor (hasAdPiBase_brD sh v) ih

def brTensorListCBase0Iso (sh : MatrixShape) :
    (l : List (Fin sh.s)) → (brTensorListCRPolyBChain sh l).base 0 ≅ RationalGL2.trivialB ℤ
  | [] => Iso.refl _
  | _ :: vs => tensorBase0Iso (Iso.refl _) (brTensorListCBase0Iso sh vs)

def brTensorListDBase0Iso (sh : MatrixShape) :
    (l : List (Fin sh.s)) → (brTensorListDRPolyBChain sh l).base 0 ≅ RationalGL2.trivialB ℤ
  | [] => Iso.refl _
  | _ :: vs => tensorBase0Iso (Iso.refl _) (brTensorListDBase0Iso sh vs)

lemma deg0Compat_brTensorList (sh : MatrixShape) (l : List (Fin sh.s)) :
    Deg0Compat (brTensorListRPolyBChainMap sh l)
      (brTensorListCBase0Iso sh l) (brTensorListDBase0Iso sh l) := by
  induction l with
  | nil =>
    dsimp only [Deg0Compat]
    change ((unitRPolyBChain sh).equiv 0).symm
      (((unitRPolyBChain sh).equiv 0)
        (rPolyTensorTmul 1 ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)))) =
      rPolyTensorTmul 1 ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ))
    exact LinearEquiv.symm_apply_apply _ _
  | cons v vs ih =>
    exact deg0Compat_tensor (brRPolyBChainMap sh v) (brTensorListRPolyBChainMap sh vs)
      (Iso.refl _) (Iso.refl _) (brTensorListCBase0Iso sh vs) (brTensorListDBase0Iso sh vs)
      (deg0Compat_br sh v) ih

lemma brTensorListCRPolyBChain_C (sh : MatrixShape) (l : List (Fin sh.s)) :
    (brTensorListCRPolyBChain sh l).C = brTensorListC sh l := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    change tensorChainComplex (RPoly sh) (brFactorC sh v) (brTensorListCRPolyBChain sh vs).C = _
    rw [ih]; rfl

lemma brTensorListDRPolyBChain_C (sh : MatrixShape) (l : List (Fin sh.s)) :
    (brTensorListDRPolyBChain sh l).C = brTensorListD sh l := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    change tensorChainComplex (RPoly sh) (brFactorD sh v) (brTensorListDRPolyBChain sh vs).C = _
    rw [ih]; rfl

def complexCRPolyBChain (sh : MatrixShape) : RPolyBChain sh :=
  tensorRPolyBChain (koszulCRPolyBChain sh) (brTensorListCRPolyBChain sh (activeBlocks sh))

def complexDRPolyBChain (sh : MatrixShape) : RPolyBChain sh :=
  tensorRPolyBChain (koszulDRPolyBChain sh) (brTensorListDRPolyBChain sh (activeBlocks sh))

def complexCDRPolyBChainMap (sh : MatrixShape) :
    RPolyBChainMap (complexCRPolyBChain sh) (complexDRPolyBChain sh) :=
  tensorRPolyBChainMap (koszulRPolyBChainMap sh) (brTensorListRPolyBChainMap sh (activeBlocks sh))

lemma complexCRPolyBChain_C (sh : MatrixShape) :
    (complexCRPolyBChain sh).C = complexC sh := by
  change tensorChainComplex (RPoly sh) (koszulFactorC sh)
    (brTensorListCRPolyBChain sh (activeBlocks sh)).C = _
  rw [brTensorListCRPolyBChain_C]

lemma complexDRPolyBChain_C (sh : MatrixShape) :
    (complexDRPolyBChain sh).C = complexD sh := by
  change tensorChainComplex (RPoly sh) (koszulFactorD sh)
    (brTensorListDRPolyBChain sh (activeBlocks sh)).C = _
  rw [brTensorListDRPolyBChain_C]

lemma hasAdPiBase_complexD (sh : MatrixShape) :
    HasAdPiBase sh (complexDRPolyBChain sh) :=
  hasAdPiBase_tensor (hasAdPiBase_koszulD sh) (hasAdPiBase_brTensorListD sh (activeBlocks sh))

def replaceDeg0Obj (sh : MatrixShape) (X : ChainComplex (RationalGL2.BMod ℤ) ℕ) :
    ℕ → RationalGL2.BMod ℤ
  | 0 => RPolyBMod sh
  | n + 1 => X.X (n + 1)

def replaceDeg0Diff (sh : MatrixShape) (X : ChainComplex (RationalGL2.BMod ℤ) ℕ)
    (iso0 : X.X 0 ≅ RPolyBMod sh) :
    ∀ n : ℕ, replaceDeg0Obj sh X (n + 1) ⟶ replaceDeg0Obj sh X n
  | 0 => X.d 1 0 ≫ iso0.hom
  | n + 1 => X.d (n + 2) (n + 1)

def replaceDeg0 (sh : MatrixShape) (X : ChainComplex (RationalGL2.BMod ℤ) ℕ)
    (iso0 : X.X 0 ≅ RPolyBMod sh) : ChainComplex (RationalGL2.BMod ℤ) ℕ :=
  ChainComplex.of (replaceDeg0Obj sh X) (replaceDeg0Diff sh X iso0) fun n ↦ by
    cases n with
    | zero =>
      change X.d 2 1 ≫ (X.d 1 0 ≫ iso0.hom) = 0
      rw [← Category.assoc, X.d_comp_d, Limits.zero_comp]
    | succ n => exact X.d_comp_d (n + 3) (n + 2) (n + 1)

def replaceDeg0Map (sh : MatrixShape) {X Y : ChainComplex (RationalGL2.BMod ℤ) ℕ}
    (φ : X ⟶ Y) (isoX : X.X 0 ≅ RPolyBMod sh) (isoY : Y.X 0 ≅ RPolyBMod sh)
    (h0 : φ.f 0 ≫ isoY.hom = isoX.hom) :
    replaceDeg0 sh X isoX ⟶ replaceDeg0 sh Y isoY :=
  ChainComplex.ofHom
    (fun | 0 => 𝟙 (RPolyBMod sh) | n + 1 => φ.f (n + 1))
    (fun n ↦ by
      cases n with
      | zero =>
        change φ.f 1 ≫ (Y.d 1 0 ≫ isoY.hom) = (X.d 1 0 ≫ isoX.hom) ≫ 𝟙 (RPolyBMod sh)
        rw [Category.comp_id, ← Category.assoc, φ.comm 1 0, Category.assoc, h0]
      | succ n =>
        simp only [replaceDeg0, ChainComplex.of_d, replaceDeg0Diff]
        exact φ.comm (n + 2) (n + 1))

lemma range_comp_linearEquiv_eq {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (e₁ e₂ : N ≃ₗ[R] R) :
    LinearMap.range (e₁.toLinearMap.comp f) = LinearMap.range (e₂.toLinearMap.comp f) := by
  let u : R ≃ₗ[R] R := e₂.symm.trans e₁
  ext y
  simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨u 1 • m, ?_⟩
    rw [map_smul, map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul,
      mul_one]
    exact congrArg e₁ (e₂.symm_apply_apply (f m))
  · rintro ⟨m, rfl⟩
    refine ⟨u.symm 1 • m, ?_⟩
    rw [map_smul, map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul,
      mul_one]
    exact congrArg e₂ (e₁.symm_apply_apply (f m))

lemma range_replaceDeg0_d1 {sh : MatrixShape} (P : RPolyBChain sh)
    (e0 : P.base 0 ≅ RationalGL2.trivialB ℤ)
    (eOld : ↥(P.C.X 0) ≃ₗ[RPoly sh] RPoly sh) (I : Ideal (RPoly sh))
    (hI : LinearMap.range (eOld.toLinearMap.comp (P.C.d 1 0).hom) = I) :
    LinearMap.range (RationalGL2.toBLinearMap ℤ
      ((replaceDeg0 sh (toBChainComplex P) (bIsoRPolyOfTriv sh e0)).d 1 0 ≫ eqToHom rfl)) =
      I.restrictScalars ℤ := by
  have hR : LinearMap.range
      (((P.equiv 0).symm.trans (rPolyTensorEquivOfTriv sh e0)).toLinearMap.comp (P.C.d 1 0).hom) =
      I := by
    rw [range_comp_linearEquiv_eq (P.C.d 1 0).hom _ eOld, hI]
  ext y
  change y ∈ LinearMap.range (RationalGL2.toBLinearMap ℤ
      ((replaceDeg0 sh (toBChainComplex P) (bIsoRPolyOfTriv sh e0)).d 1 0 ≫ eqToHom rfl)) ↔
    (y : RPoly sh) ∈ I
  rw [← hR]
  simp only [LinearMap.mem_range]
  have hd_hom : (replaceDeg0 sh (toBChainComplex P) (bIsoRPolyOfTriv sh e0)).d 1 0 =
      (toBChainComplex P).d 1 0 ≫ (bIsoRPolyOfTriv sh e0).hom :=
    ChainComplex.of_d (replaceDeg0Obj sh (toBChainComplex P))
      (replaceDeg0Diff sh (toBChainComplex P) (bIsoRPolyOfTriv sh e0)) 0
  have hdP_hom : (toBChainComplex P).d 1 0 =
      mkRPolyBHom sh ((P.equiv 0).symm.toLinearMap.comp
        ((P.C.d 1 0).hom.comp (P.equiv 1).toLinearMap)) (P.diffEquiv 0) :=
    ChainComplex.of_d (fun q ↦ RationalGL2.tensorB ℤ (RPolyBMod sh) (P.base q))
      (fun q ↦ mkRPolyBHom sh ((P.equiv q).symm.toLinearMap.comp
        ((P.C.d (q + 1) q).hom.comp (P.equiv (q + 1)).toLinearMap)) (P.diffEquiv q)) 0
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨P.equiv 1 ⟨x⟩, ?_⟩
    let x1 : ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) (P.base 0)) := (toBChainComplex P).d 1 0 x
    have hR1 : (RationalGL2.toBLinearMap ℤ
        ((replaceDeg0 sh (toBChainComplex P) (bIsoRPolyOfTriv sh e0)).d 1 0 ≫ eqToHom rfl)) x =
        ((bIsoRPolyOfTriv sh e0).hom x1 : RPoly sh) := by
      rw [hd_hom]; rfl
    have hd2 : x1 = ((P.equiv 0).symm ((P.C.d 1 0).hom (P.equiv 1 ⟨x⟩))).val :=
      congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) hdP_hom) x
    rw [hR1, bIsoRPolyOfTriv_hom_apply, hd2]
    rfl
  · rintro ⟨z, rfl⟩
    refine ⟨((P.equiv 1).symm z).val, ?_⟩
    let x1 : ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) (P.base 0)) :=
      (toBChainComplex P).d 1 0 ((P.equiv 1).symm z).val
    have hL1 : (RationalGL2.toBLinearMap ℤ
        ((replaceDeg0 sh (toBChainComplex P) (bIsoRPolyOfTriv sh e0)).d 1 0 ≫ eqToHom rfl))
        ((P.equiv 1).symm z).val = ((bIsoRPolyOfTriv sh e0).hom x1 : RPoly sh) := by
      rw [hd_hom]; rfl
    have hd2 : x1 = ((P.equiv 0).symm ((P.C.d 1 0).hom (P.equiv 1 ((P.equiv 1).symm z)))).val :=
      congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) hdP_hom) ((P.equiv 1).symm z).val
    rw [hL1, bIsoRPolyOfTriv_hom_apply, hd2, LinearEquiv.apply_symm_apply]
    rfl

lemma exists_borelLift_of_rPolyBChain {sh : MatrixShape} (PC PD : RPolyBChain sh)
    (φCD : RPolyBChainMap PC PD)
    (ePC0 : PC.base 0 ≅ RationalGL2.trivialB ℤ)
    (ePD0 : PD.base 0 ≅ RationalGL2.trivialB ℤ)
    (hdeg0 : Deg0Compat φCD ePC0 ePD0)
    (hPC : PC.C = complexC sh) (hPD : PD.C = complexD sh)
    (hD_ad : HasAdPiBase sh PD) :
    ∃ (CB DB : ChainComplex (RationalGL2.BMod ℤ) ℕ) (φB : CB ⟶ DB)
      (hC0 : CB.X 0 = RPolyBMod sh) (hD0 : DB.X 0 = RPolyBMod sh)
      (eC : ∀ q : ℕ, (CB.X q : Type) ≃ₗ[ℤ] ((complexC sh).X q : Type)),
      (φB.f 0 = eqToHom (hC0.trans hD0.symm)) ∧
      (∀ (q : ℕ) (x : CB.X (q + 1)),
        eC q ((CB.d (q + 1) q) x) = ((complexC sh).d (q + 1) q).hom (eC (q + 1) x)) ∧
      LinearMap.range (RationalGL2.toBLinearMap ℤ (CB.d 1 0 ≫ eqToHom hC0)) =
        (idealJ' sh).restrictScalars ℤ ∧
      LinearMap.range (RationalGL2.toBLinearMap ℤ (DB.d 1 0 ≫ eqToHom hD0)) =
        (idealJ sh).restrictScalars ℤ ∧
      (∀ q : ℕ, 1 ≤ q → ∀ i : ℕ, 1 ≤ i →
        Subsingleton (RationalGL2.borelCohomology ℤ (DB.X q) i)) := by
  let isoC0 := bIsoRPolyOfTriv sh ePC0
  let isoD0 := bIsoRPolyOfTriv sh ePD0
  let CB := replaceDeg0 sh (toBChainComplex PC) isoC0
  let DB := replaceDeg0 sh (toBChainComplex PD) isoD0
  let φB : CB ⟶ DB := replaceDeg0Map sh (toBChainMap φCD.f φCD.equiv) isoC0 isoD0
    (deg0Compat_bHom φCD ePC0 ePD0 hdeg0)
  let toIntEquiv (q : ℕ) :
      ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) (PC.base q)) ≃ₗ[ℤ] ↥((complexC sh).X q) :=
    let eR : RPolyTensor sh (PC.base q) ≃ₗ[RPoly sh] ↥((complexC sh).X q) :=
      hPC ▸ PC.equiv q
    { toFun := fun x ↦ eR ⟨x⟩
      invFun := fun y ↦ (eR.symm y).val
      left_inv := fun x ↦ congrArg RPolyTensor.val (eR.symm_apply_apply ⟨x⟩)
      right_inv := fun y ↦ eR.apply_symm_apply y
      map_add' := fun x y ↦ eR.map_add ⟨x⟩ ⟨y⟩
      map_smul' := fun n x ↦ by
        dsimp only [RingHom.id_apply]
        rw [intModule_smul_eq_zsmul _ n x, intModule_smul_eq_zsmul _ n (eR ⟨x⟩)]
        exact eR.toAddMonoidHom.map_zsmul n ⟨x⟩ }
  let isoC0InvEquiv :
      ↥(RPolyBMod sh) ≃ₗ[ℤ] ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) (PC.base 0)) :=
    { toFun := fun x ↦ isoC0.inv x
      invFun := fun y ↦ isoC0.hom y
      left_inv := fun x ↦
        congrFun (congrArg (fun g : RPolyBMod sh ⟶ RPolyBMod sh ↦ (g : _ → _)) isoC0.inv_hom_id) x
      right_inv := fun y ↦
        congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) isoC0.hom_inv_id) y
      map_add' := fun x y ↦ (RationalGL2.toBLinearMap ℤ isoC0.inv).map_add x y
      map_smul' := fun n x ↦ (RationalGL2.toBLinearMap ℤ isoC0.inv).map_smul n x }
  let eC : ∀ q : ℕ, (CB.X q : Type) ≃ₗ[ℤ] ((complexC sh).X q : Type)
    | 0 => isoC0InvEquiv.trans (toIntEquiv 0)
    | n + 1 => toIntEquiv (n + 1)
  have hdiff_base : ∀ (q : ℕ) (x : ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) (PC.base (q + 1)))),
      toIntEquiv q (((toBChainComplex PC).d (q + 1) q) x) =
        ((complexC sh).d (q + 1) q).hom (toIntEquiv (q + 1) x) := by
    intro q x
    have hd : (((toBChainComplex PC).d (q + 1) q) x :
        ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) (PC.base q))) =
        ((PC.equiv q).symm ((PC.C.d (q + 1) q).hom (PC.equiv (q + 1) ⟨x⟩))).val := by
      dsimp only [toBChainComplex]
      rw [ChainComplex.of_d]
      rfl
    rw [hd]
    have hstep : ∀ (C' : ChainComplex (ModuleCat.{0} (RPoly sh)) ℕ) (hEq : PC.C = C'),
        (hEq ▸ PC.equiv q) ((PC.equiv q).symm ((PC.C.d (q + 1) q).hom (PC.equiv (q + 1) ⟨x⟩))) =
          (C'.d (q + 1) q).hom ((hEq ▸ PC.equiv (q + 1)) ⟨x⟩) := by
      intro C' hEq; subst hEq; rw [LinearEquiv.apply_symm_apply]
    exact hstep (complexC sh) hPC
  obtain ⟨eCOld, eDOld, _, hJ', hJ⟩ := complexCD_deg0_range sh
  have hImC : LinearMap.range (RationalGL2.toBLinearMap ℤ (CB.d 1 0 ≫ eqToHom rfl)) =
      (idealJ' sh).restrictScalars ℤ := by
    have hJ'PC : ∃ e : ↥(PC.C.X 0) ≃ₗ[RPoly sh] RPoly sh,
        LinearMap.range (e.toLinearMap.comp (PC.C.d 1 0).hom) = idealJ' sh := by
      rw [hPC]; exact ⟨eCOld, hJ'⟩
    obtain ⟨e, he⟩ := hJ'PC
    exact range_replaceDeg0_d1 PC ePC0 e (idealJ' sh) he
  have hImD : LinearMap.range (RationalGL2.toBLinearMap ℤ (DB.d 1 0 ≫ eqToHom rfl)) =
      (idealJ sh).restrictScalars ℤ := by
    have hJPD : ∃ e : ↥(PD.C.X 0) ≃ₗ[RPoly sh] RPoly sh,
        LinearMap.range (e.toLinearMap.comp (PD.C.d 1 0).hom) = idealJ sh := by
      rw [hPD]; exact ⟨eDOld, hJ⟩
    obtain ⟨e, he⟩ := hJPD
    exact range_replaceDeg0_d1 PD ePD0 e (idealJ sh) he
  refine ⟨CB, DB, φB, rfl, rfl, eC, rfl, ?_, hImC, hImD, ?_⟩
  · intro q x
    cases q with
    | zero =>
      have hd0_hom : CB.d 1 0 = (toBChainComplex PC).d 1 0 ≫ isoC0.hom :=
        ChainComplex.of_d (replaceDeg0Obj sh (toBChainComplex PC))
          (replaceDeg0Diff sh (toBChainComplex PC) isoC0) 0
      have hd0 : (CB.d 1 0) x = isoC0.hom (((toBChainComplex PC).d 1 0) x) :=
        congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) hd0_hom) x
      change toIntEquiv 0 (isoC0.inv ((CB.d 1 0) x)) = _
      rw [hd0]
      have h1 : isoC0.inv (isoC0.hom (((toBChainComplex PC).d 1 0) x)) =
          ((toBChainComplex PC).d 1 0) x :=
        congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) isoC0.hom_inv_id) _
      rw [h1]
      exact hdiff_base 0 x
    | succ n =>
      have hd_hom : CB.d (n + 2) (n + 1) = (toBChainComplex PC).d (n + 2) (n + 1) :=
        ChainComplex.of_d (replaceDeg0Obj sh (toBChainComplex PC))
          (replaceDeg0Diff sh (toBChainComplex PC) isoC0) (n + 1)
      have hd : (CB.d (n + 2) (n + 1)) x = ((toBChainComplex PC).d (n + 2) (n + 1)) x :=
        congrFun (congrArg (fun g : _ ⟶ _ ↦ (g : _ → _)) hd_hom) x
      change toIntEquiv (n + 1) ((CB.d (n + 2) (n + 1)) x) = _
      rw [hd]
      exact hdiff_base (n + 1) x
  · intro q hq i hi
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨n, rfl⟩
    exact borelCohomology_hasAdPiBase_subsingleton hD_ad (n + 1) hi

theorem exists_borelLift_complexCD (sh : MatrixShape) :
    ∃ (CB DB : ChainComplex (RationalGL2.BMod ℤ) ℕ) (φB : CB ⟶ DB)
      (hC0 : CB.X 0 = RPolyBMod sh) (hD0 : DB.X 0 = RPolyBMod sh)
      (eC : ∀ q : ℕ, (CB.X q : Type) ≃ₗ[ℤ] ((complexC sh).X q : Type)),
      (φB.f 0 = eqToHom (hC0.trans hD0.symm)) ∧
      (∀ (q : ℕ) (x : CB.X (q + 1)),
        eC q ((CB.d (q + 1) q) x) = ((complexC sh).d (q + 1) q).hom (eC (q + 1) x)) ∧
      LinearMap.range (RationalGL2.toBLinearMap ℤ (CB.d 1 0 ≫ eqToHom hC0)) =
        (idealJ' sh).restrictScalars ℤ ∧
      LinearMap.range (RationalGL2.toBLinearMap ℤ (DB.d 1 0 ≫ eqToHom hD0)) =
        (idealJ sh).restrictScalars ℤ ∧
      (∀ q : ℕ, 1 ≤ q → ∀ i : ℕ, 1 ≤ i →
        Subsingleton (RationalGL2.borelCohomology ℤ (DB.X q) i)) :=
  exists_borelLift_of_rPolyBChain (complexCRPolyBChain sh) (complexDRPolyBChain sh)
    (complexCDRPolyBChainMap sh)
    (tensorBase0Iso (koszulCBase0Iso sh) (brTensorListCBase0Iso sh (activeBlocks sh)))
    (tensorBase0Iso (koszulDBase0Iso sh) (brTensorListDBase0Iso sh (activeBlocks sh)))
    (deg0Compat_tensor (koszulRPolyBChainMap sh) (brTensorListRPolyBChainMap sh (activeBlocks sh))
      (koszulCBase0Iso sh) (koszulDBase0Iso sh)
      (brTensorListCBase0Iso sh (activeBlocks sh)) (brTensorListDBase0Iso sh (activeBlocks sh))
      (deg0Compat_koszul sh) (deg0Compat_brTensorList sh (activeBlocks sh)))
    (complexCRPolyBChain_C sh) (complexDRPolyBChain_C sh) (hasAdPiBase_complexD sh)

end FullAssembly

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
