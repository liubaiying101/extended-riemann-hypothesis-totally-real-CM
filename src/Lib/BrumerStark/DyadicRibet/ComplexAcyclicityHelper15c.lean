module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper15
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper15b
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section BarWordDiffCompatSucc

def barWordDiffCompPre (sh : MatrixShape) (n : ℕ) (s : Fin (n + 3) → Fin 2)
    (t : Fin (n + 2) → Fin 2) :
    Lib.General.Algebra.Determinantal.barWordMod (RPoly sh) (Fin 2 → RPoly sh) (n + 3) s →ₗ[RPoly sh]
      Lib.General.Algebra.Determinantal.barWordMod (RPoly sh) (Fin 2 → RPoly sh) (n + 2) t :=
  if hlast : s (Fin.last (n + 2)) = t (Fin.last (n + 1)) then
    TensorProduct.map
      (Lib.General.Algebra.Determinantal.barWordDiffComp (RPoly sh) (Fin 2 → RPoly sh) n
        (Fin.init s) (Fin.init t))
      (Lib.General.Algebra.Determinantal.extCast (by rw [hlast]))
  else 0

def barWordDiffCompTail (sh : MatrixShape) (n : ℕ) (s : Fin (n + 3) → Fin 2)
    (t : Fin (n + 2) → Fin 2) :
    Lib.General.Algebra.Determinantal.barWordMod (RPoly sh) (Fin 2 → RPoly sh) (n + 3) s →ₗ[RPoly sh]
      Lib.General.Algebra.Determinantal.barWordMod (RPoly sh) (Fin 2 → RPoly sh) (n + 2) t :=
  if htail : Fin.init (Fin.init s) = Fin.init t ∧
      s (Fin.last (n + 1)).castSucc = 0 ∧ s (Fin.last (n + 2)) = 0 ∧ t (Fin.last (n + 1)) = 1 then
    ((-1 : RPoly sh) ^ (n + 2)) •
      ((TensorProduct.map (htail.1 ▸ LinearMap.id)
          (Lib.General.Algebra.Determinantal.extCast (by simp [htail.2.2.2]))).comp
        ((TensorProduct.map LinearMap.id
            (TensorProduct.lift (Lib.General.Algebra.Determinantal.wedge11
              (Module.Dual (RPoly sh) (Fin 2 → RPoly sh))))).comp
          ((TensorProduct.assoc (RPoly sh) _ _ _).toLinearMap.comp
            (TensorProduct.map
              (TensorProduct.map LinearMap.id
                (Lib.General.Algebra.Determinantal.extCast (by simp [Fin.init_def, htail.2.1])))
              (Lib.General.Algebra.Determinantal.extCast (by simp [htail.2.2.1]))))))
  else 0

def barWordDiffBPre (n : ℕ) (s : Fin (n + 3) → Fin 2) (t : Fin (n + 2) → Fin 2) :
    barWordBase (n + 3) s ⟶ barWordBase (n + 2) t :=
  if hlast : s (Fin.last (n + 2)) = t (Fin.last (n + 1)) then
    tensorBMap ℤ (barWordDiffB n (Fin.init s) (Fin.init t)) (barWordStepCast hlast)
  else 0

def barWordDiffBTail (n : ℕ) (s : Fin (n + 3) → Fin 2) (t : Fin (n + 2) → Fin 2) :
    barWordBase (n + 3) s ⟶ barWordBase (n + 2) t :=
  if htail : Fin.init (Fin.init s) = Fin.init t ∧
      s (Fin.last (n + 1)).castSucc = 0 ∧ s (Fin.last (n + 2)) = 0 ∧ t (Fin.last (n + 1)) = 1 then
    ((-1 : ℤ) ^ (n + 2)) •
      ((tensorBMap ℤ (tensorBMap ℤ (𝟙 _) (eqToHom (by simp [Fin.init_def, htail.2.1])))
          (eqToHom (by simp [htail.2.2.1])) ≫ (tensorBAssoc ℤ _ _ _).hom) ≫
        (tensorBMap ℤ (barWordBaseCast htail.1) wedge11B ≫
          tensorBMap ℤ (𝟙 _) (eqToHom (by simp [htail.2.2.2]))))
  else 0

lemma barWordDiffCompPre_pos (sh : MatrixShape) (n : ℕ) (s : Fin (n + 3) → Fin 2)
    (t : Fin (n + 2) → Fin 2) (hlast : s (Fin.last (n + 2)) = t (Fin.last (n + 1)))
    (a : Lib.General.Algebra.Determinantal.barWordMod (RPoly sh) (Fin 2 → RPoly sh) (n + 2) (Fin.init s))
    (b : ⋀[RPoly sh]^((s (Fin.last (n + 2))).val + 1) (Module.Dual (RPoly sh) (Fin 2 → RPoly sh))) :
    barWordDiffCompPre sh n s t (a ⊗ₜ[RPoly sh] b) =
      (Lib.General.Algebra.Determinantal.barWordDiffComp (RPoly sh) (Fin 2 → RPoly sh) n
          (Fin.init s) (Fin.init t) a ⊗ₜ[RPoly sh]
        Lib.General.Algebra.Determinantal.extCast (by rw [hlast]) b :
        Lib.General.Algebra.Determinantal.barWordMod (RPoly sh) (Fin 2 → RPoly sh) (n + 2) t) := by
  have h : barWordDiffCompPre sh n s t = TensorProduct.map
      (Lib.General.Algebra.Determinantal.barWordDiffComp (RPoly sh) (Fin 2 → RPoly sh) n
        (Fin.init s) (Fin.init t))
      (Lib.General.Algebra.Determinantal.extCast (by rw [hlast])) := dite_eq_left hlast
  rw [h]; exact TensorProduct.map_tmul _ _ a b

lemma barWordDiffBPre_pos (n : ℕ) (s : Fin (n + 3) → Fin 2) (t : Fin (n + 2) → Fin 2)
    (hlast : s (Fin.last (n + 2)) = t (Fin.last (n + 1)))
    (a : barWordBase (n + 2) (Fin.init s))
    (b : ↥(if s (Fin.last (n + 2)) = 0 then VmatDual else RationalGL2.charModule ℤ (-1) 1 :
      RationalGL2.BMod ℤ)) :
    barWordDiffBPre n s t (a ⊗ₜ[ℤ] b) =
      (barWordDiffB n (Fin.init s) (Fin.init t) a ⊗ₜ[ℤ] barWordStepCast hlast b :
        ↥(barWordBase (n + 2) t)) := by
  have h : barWordDiffBPre n s t =
      tensorBMap ℤ (barWordDiffB n (Fin.init s) (Fin.init t)) (barWordStepCast hlast) :=
    dite_eq_left hlast
  rw [h]; rfl

lemma barWordDiffCompTail_pos (sh : MatrixShape) (n : ℕ) (s : Fin (n + 3) → Fin 2)
    (t : Fin (n + 2) → Fin 2)
    (htail : Fin.init (Fin.init s) = Fin.init t ∧
      s (Fin.last (n + 1)).castSucc = 0 ∧ s (Fin.last (n + 2)) = 0 ∧ t (Fin.last (n + 1)) = 1)
    (y : Lib.General.Algebra.Determinantal.barWordMod (RPoly sh) (Fin 2 → RPoly sh) (n + 1)
      (Fin.init (Fin.init s)))
    (a : ⋀[RPoly sh]^((Fin.init s (Fin.last (n + 1))).val + 1) (Module.Dual (RPoly sh) (Fin 2 → RPoly sh)))
    (b : ⋀[RPoly sh]^((s (Fin.last (n + 2))).val + 1) (Module.Dual (RPoly sh) (Fin 2 → RPoly sh))) :
    barWordDiffCompTail sh n s t ((y ⊗ₜ[RPoly sh] a) ⊗ₜ[RPoly sh] b) =
      ((-1 : RPoly sh) ^ (n + 2)) •
        (((htail.1 ▸ (LinearMap.id : Lib.General.Algebra.Determinantal.barWordMod (RPoly sh)
            (Fin 2 → RPoly sh) (n + 1) (Fin.init (Fin.init s)) →ₗ[RPoly sh] _) :
          _ →ₗ[RPoly sh] Lib.General.Algebra.Determinantal.barWordMod (RPoly sh)
            (Fin 2 → RPoly sh) (n + 1) (Fin.init t)) y) ⊗ₜ[RPoly sh]
          Lib.General.Algebra.Determinantal.extCast (by simp [htail.2.2.2])
            (Lib.General.Algebra.Determinantal.wedge11 (Module.Dual (RPoly sh) (Fin 2 → RPoly sh))
              (Lib.General.Algebra.Determinantal.extCast (by simp [Fin.init_def, htail.2.1]) a)
              (Lib.General.Algebra.Determinantal.extCast (by simp [htail.2.2.1]) b)) :
        Lib.General.Algebra.Determinantal.barWordMod (RPoly sh) (Fin 2 → RPoly sh) (n + 2) t) := by
  have h : barWordDiffCompTail sh n s t = ((-1 : RPoly sh) ^ (n + 2)) •
      ((TensorProduct.map (htail.1 ▸ LinearMap.id)
          (Lib.General.Algebra.Determinantal.extCast (by simp [htail.2.2.2]))).comp
        ((TensorProduct.map LinearMap.id
            (TensorProduct.lift (Lib.General.Algebra.Determinantal.wedge11
              (Module.Dual (RPoly sh) (Fin 2 → RPoly sh))))).comp
          ((TensorProduct.assoc (RPoly sh) _ _ _).toLinearMap.comp
            (TensorProduct.map
              (TensorProduct.map LinearMap.id
                (Lib.General.Algebra.Determinantal.extCast (by simp [Fin.init_def, htail.2.1])))
              (Lib.General.Algebra.Determinantal.extCast (by simp [htail.2.2.1])))))) :=
    dite_eq_left htail
  rw [h]; rfl

lemma barWordDiffBTail_pos (n : ℕ) (s : Fin (n + 3) → Fin 2) (t : Fin (n + 2) → Fin 2)
    (htail : Fin.init (Fin.init s) = Fin.init t ∧
      s (Fin.last (n + 1)).castSucc = 0 ∧ s (Fin.last (n + 2)) = 0 ∧ t (Fin.last (n + 1)) = 1)
    (y : barWordBase (n + 1) (Fin.init (Fin.init s)))
    (a : ↥(if Fin.init s (Fin.last (n + 1)) = 0 then VmatDual else RationalGL2.charModule ℤ (-1) 1 :
      RationalGL2.BMod ℤ))
    (b : ↥(if s (Fin.last (n + 2)) = 0 then VmatDual else RationalGL2.charModule ℤ (-1) 1 :
      RationalGL2.BMod ℤ)) :
    barWordDiffBTail n s t ((y ⊗ₜ[ℤ] a) ⊗ₜ[ℤ] b) =
      ((-1 : ℤ) ^ (n + 2)) •
        (barWordBaseCast htail.1 y ⊗ₜ[ℤ]
          (eqToHom (by simp [htail.2.2.2]) : RationalGL2.charModule ℤ (-1) 1 ⟶ _)
            (wedge11B ((eqToHom (by simp [Fin.init_def, htail.2.1]) : _ ⟶ VmatDual) a ⊗ₜ[ℤ]
              (eqToHom (by simp [htail.2.2.1]) : _ ⟶ VmatDual) b)) :
        ↥(barWordBase (n + 2) t)) := by
  let g : barWordBase (n + 3) s ⟶ barWordBase (n + 2) t :=
    (tensorBMap ℤ (tensorBMap ℤ (𝟙 _) (eqToHom (by simp [Fin.init_def, htail.2.1])))
        (eqToHom (by simp [htail.2.2.1])) ≫ (tensorBAssoc ℤ _ _ _).hom) ≫
      (tensorBMap ℤ (barWordBaseCast htail.1) wedge11B ≫
        tensorBMap ℤ (𝟙 _) (eqToHom (by simp [htail.2.2.2])))
  let z : ↥(barWordBase (n + 3) s) := (y ⊗ₜ[ℤ] a) ⊗ₜ[ℤ] b
  have h : barWordDiffBTail n s t = ((-1 : ℤ) ^ (n + 2)) • g := dite_eq_left htail
  have hg : g z =
      (barWordBaseCast htail.1 y ⊗ₜ[ℤ]
        (eqToHom (by simp [htail.2.2.2]) : RationalGL2.charModule ℤ (-1) 1 ⟶ _)
          (wedge11B ((eqToHom (by simp [Fin.init_def, htail.2.1]) : _ ⟶ VmatDual) a ⊗ₜ[ℤ]
            (eqToHom (by simp [htail.2.2.1]) : _ ⟶ VmatDual) b)) :
      ↥(barWordBase (n + 2) t)) := rfl
  change barWordDiffBTail n s t z = _
  rw [h, bHom_zsmul_apply, hg]
  rfl

lemma barWordDiffComp_succ_eq (sh : MatrixShape) (n : ℕ) (s : Fin (n + 3) → Fin 2)
    (t : Fin (n + 2) → Fin 2) :
    Lib.General.Algebra.Determinantal.barWordDiffComp (RPoly sh) (Fin 2 → RPoly sh) (n + 1) s t =
      barWordDiffCompPre sh n s t + barWordDiffCompTail sh n s t := rfl

lemma barWordDiffB_succ_eq (n : ℕ) (s : Fin (n + 3) → Fin 2) (t : Fin (n + 2) → Fin 2) :
    barWordDiffB (n + 1) s t = barWordDiffBPre n s t + barWordDiffBTail n s t := rfl

lemma barWordDiffComp_compat (sh : MatrixShape) :
    ∀ (n : ℕ) (s : Fin (n + 2) → Fin 2) (t : Fin (n + 1) → Fin 2),
      (barWordEquiv sh (n + 1) t).symm.toLinearMap.comp
        ((Lib.General.Algebra.Determinantal.barWordDiffComp (RPoly sh) (Fin 2 → RPoly sh) n s t).comp
          (barWordEquiv sh (n + 2) s).toLinearMap) =
      rPolyTensorMap sh (barWordDiffB n s t) := by
  intro n
  induction n with
  | zero => exact barWordDiffComp_compat_zero sh
  | succ n ih =>
    intro s t
    refine rPolyTensor_linearMap_ext_basis (barWordBaseBasis (n + 3) s) fun i ↦ ?_
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [barWordEquiv_tmul, one_smul, barWordDiffComp_succ_eq, LinearMap.add_apply, map_add,
      barWordDiffB_succ_eq, rPolyTensorMap_add]
    let i1 : barWordIdx (n + 2) (Fin.init s) := i.1
    let i2 : if s (Fin.last (n + 2)) = 0 then Fin 2 else PUnit.{1} := i.2
    let i11 : barWordIdx (n + 1) (Fin.init (Fin.init s)) := i1.1
    let i12 : if Fin.init s (Fin.last (n + 1)) = 0 then Fin 2 else PUnit.{1} := i1.2
    congr 1
    · by_cases hlast : s (Fin.last (n + 2)) = t (Fin.last (n + 1))
      · apply (barWordEquiv sh (n + 2) t).injective
        rw [LinearEquiv.apply_symm_apply]
        have hC : barWordDiffCompPre sh n s t (barWordModBasis (RPoly sh) (n + 3) s i) =
            (Lib.General.Algebra.Determinantal.barWordDiffComp (RPoly sh) (Fin 2 → RPoly sh) n
                (Fin.init s) (Fin.init t) (barWordModBasis (RPoly sh) (n + 2) (Fin.init s) i1) ⊗ₜ[RPoly sh]
              Lib.General.Algebra.Determinantal.extCast (by rw [hlast])
                (barWordModStepBasis (RPoly sh) (s (Fin.last (n + 2))) i2) :
              Lib.General.Algebra.Determinantal.barWordMod (RPoly sh) (Fin 2 → RPoly sh) (n + 2) t) := by
          rw [barWordModBasis_succ (RPoly sh) (n + 2) s i]
          exact barWordDiffCompPre_pos sh n s t hlast _ _
        have hB : barWordDiffBPre n s t (barWordBaseBasis (n + 3) s i) =
            (barWordDiffB n (Fin.init s) (Fin.init t) (barWordBaseBasis (n + 2) (Fin.init s) i1) ⊗ₜ[ℤ]
              barWordStepCast hlast (barWordStepBasis (s (Fin.last (n + 2))) i2) :
              ↥(barWordBase (n + 2) t)) := by
          rw [barWordBaseBasis_succ (n + 2) s i]
          exact barWordDiffBPre_pos n s t hlast _ _
        have hih := LinearMap.congr_fun (ih (Fin.init s) (Fin.init t))
          (rPolyTensorTmul 1 (barWordBaseBasis (n + 2) (Fin.init s) i1))
        have hih' : Lib.General.Algebra.Determinantal.barWordDiffComp (RPoly sh) (Fin 2 → RPoly sh) n
            (Fin.init s) (Fin.init t) (barWordModBasis (RPoly sh) (n + 2) (Fin.init s) i1) =
            barWordEquiv sh (n + 1) (Fin.init t)
              (rPolyTensorTmul 1 (barWordDiffB n (Fin.init s) (Fin.init t)
                (barWordBaseBasis (n + 2) (Fin.init s) i1))) := by
          have h1 := congrArg (barWordEquiv sh (n + 1) (Fin.init t)) hih
          simpa [barWordEquiv_tmul, rPolyTensorMap_tmul] using h1
        have hstepGen : ∀ (c₁ c₂ : Fin 2) (hc : c₁ = c₂) (β : if c₁ = 0 then Fin 2 else PUnit.{1}),
            Lib.General.Algebra.Determinantal.extCast (by rw [hc])
              (barWordModStepBasis (RPoly sh) c₁ β) =
            rPolyTensorBasisEquiv sh _ (barWordStepBasis c₂) (barWordModStepBasis (RPoly sh) c₂)
              (rPolyTensorTmul 1 (barWordStepCast hc (barWordStepBasis c₁ β))) := by
          rintro c₁ _ rfl β
          rw [barWordStepCast, eqToHom_refl, bHom_id_apply, rPolyTensorBasisEquiv_tmul, one_smul]
          rfl
        have hstep := hstepGen (s (Fin.last (n + 2))) (t (Fin.last (n + 1))) hlast i2
        rw [hC, rPolyTensorMap_tmul, hB, barWordEquiv_tmul_succ, hih', hstep]
      · have hC0 : barWordDiffCompPre sh n s t = 0 := by simp [barWordDiffCompPre, hlast]
        have hB0 : barWordDiffBPre n s t = 0 := by simp [barWordDiffBPre, hlast]
        rw [hC0, hB0, LinearMap.zero_apply, map_zero, rPolyTensorMap_zero]
    · by_cases htail : Fin.init (Fin.init s) = Fin.init t ∧
          s (Fin.last (n + 1)).castSucc = 0 ∧ s (Fin.last (n + 2)) = 0 ∧ t (Fin.last (n + 1)) = 1
      · rcases htail with ⟨hinit, hs1, hs2, ht1⟩
        have hα : ∀ (c : Fin 2) (hc : c = 0) (a : if c = 0 then Fin 2 else PUnit.{1}),
            ∃ a0 : Fin 2,
              Lib.General.Algebra.Determinantal.extCast (by simp [hc]) (barWordModStepBasis (RPoly sh) c a) =
                ext1DualFin2Basis (RPoly sh) a0 ∧
              (eqToHom (by simp [hc]) : (if c = 0 then VmatDual else RationalGL2.charModule ℤ (-1) 1) ⟶ VmatDual)
                (barWordStepBasis c a) = bVmatDual a0 := by
          rintro c rfl a; exact ⟨a, rfl, rfl⟩
        obtain ⟨a0, ha_mod, ha_base⟩ := hα (Fin.init s (Fin.last (n + 1))) (by simpa [Fin.init_def] using hs1) i12
        obtain ⟨b0, hb_mod, hb_base⟩ := hα (s (Fin.last (n + 2))) hs2 i2
        apply (barWordEquiv sh (n + 2) t).injective
        rw [LinearEquiv.apply_symm_apply]
        have hC : barWordDiffCompTail sh n s t (barWordModBasis (RPoly sh) (n + 3) s i) =
            ((-1 : ℤ) ^ (n + 2)) • (wedge11Sign a0 b0 •
              (((hinit ▸ (LinearMap.id : Lib.General.Algebra.Determinantal.barWordMod (RPoly sh)
                  (Fin 2 → RPoly sh) (n + 1) (Fin.init (Fin.init s)) →ₗ[RPoly sh] _) :
                _ →ₗ[RPoly sh] Lib.General.Algebra.Determinantal.barWordMod (RPoly sh)
                  (Fin 2 → RPoly sh) (n + 1) (Fin.init t))
                (barWordModBasis (RPoly sh) (n + 1) (Fin.init (Fin.init s)) i11)) ⊗ₜ[RPoly sh]
              Lib.General.Algebra.Determinantal.extCast (by simp [ht1])
                (ext2DualFin2Basis (RPoly sh) PUnit.unit) :
              Lib.General.Algebra.Determinantal.barWordMod (RPoly sh) (Fin 2 → RPoly sh) (n + 2) t)) := by
          rw [barWordModBasis_succ (RPoly sh) (n + 2) s i,
            barWordModBasis_succ (RPoly sh) (n + 1) (Fin.init s) i1]
          rw [barWordDiffCompTail_pos sh n s t ⟨hinit, hs1, hs2, ht1⟩]
          rw [ha_mod, hb_mod, wedge11_ext1DualFin2Basis, map_zsmul, TensorProduct.tmul_smul,
            show (-1 : RPoly sh) ^ (n + 2) = (((-1 : ℤ) ^ (n + 2) : ℤ) : RPoly sh) by push_cast; rfl,
            Int.cast_smul_eq_zsmul (RPoly sh)]
        let oneChar : ↥(RationalGL2.charModule ℤ (-1) 1) := charModuleBasisR ℤ (-1) 1 PUnit.unit
        let rhsLeft : ↥(barWordBase (n + 1) (Fin.init t)) :=
          barWordBaseCast hinit (barWordBaseBasis (n + 1) (Fin.init (Fin.init s)) i11)
        let rhsRight : ↥(if t (Fin.last (n + 1)) = 0 then VmatDual
            else RationalGL2.charModule ℤ (-1) 1) :=
          (eqToHom (by simp [ht1]) : RationalGL2.charModule ℤ (-1) 1 ⟶ _) oneChar
        let rhsPair : ↥(barWordBase (n + 2) t) := rhsLeft ⊗ₜ[ℤ] rhsRight
        have hB : barWordDiffBTail n s t (barWordBaseBasis (n + 3) s i) =
            ((-1 : ℤ) ^ (n + 2)) • (wedge11Sign a0 b0 • rhsPair) := by
          rw [barWordBaseBasis_succ (n + 2) s i, barWordBaseBasis_succ (n + 1) (Fin.init s) i1]
          rw [barWordDiffBTail_pos n s t ⟨hinit, hs1, hs2, ht1⟩, ha_base, hb_base, wedge11B_apply]
          have hsmGen : ∀ (c : Fin 2) (hc : c = 1),
              (eqToHom (by simp [hc]) : RationalGL2.charModule ℤ (-1) 1 ⟶
                (if c = 0 then VmatDual else RationalGL2.charModule ℤ (-1) 1))
                ((wedge11Sign a0 b0 : ℤ) : ↥(RationalGL2.charModule ℤ (-1) 1)) =
              wedge11Sign a0 b0 • (eqToHom (by simp [hc]) : RationalGL2.charModule ℤ (-1) 1 ⟶ _)
                oneChar := by
            rintro c rfl
            dsimp only [oneChar]
            rw [charModuleBasisR_apply]
            change wedge11Sign a0 b0 = wedge11Sign a0 b0 • (1 : ℤ); simp
          rw [hsmGen (t (Fin.last (n + 1))) ht1, TensorProduct.tmul_smul]
          rfl
        have hbase_cast : ∀ (u v : Fin (n + 1) → Fin 2) (huv : u = v) (y : barWordIdx (n + 1) u),
            (huv ▸ (LinearMap.id : Lib.General.Algebra.Determinantal.barWordMod (RPoly sh) (Fin 2 → RPoly sh) (n + 1) u →ₗ[RPoly sh] _) :
              _ →ₗ[RPoly sh] Lib.General.Algebra.Determinantal.barWordMod (RPoly sh) (Fin 2 → RPoly sh) (n + 1) v)
              (barWordModBasis (RPoly sh) (n + 1) u y) =
            barWordEquiv sh (n + 1) v (rPolyTensorTmul 1 (barWordBaseCast huv (barWordBaseBasis (n + 1) u y))) := by
          rintro u _ rfl y
          rw [barWordBaseCast, eqToHom_refl, bHom_id_apply, barWordEquiv_tmul, one_smul]
          rfl
        have ht_stepGen : ∀ (c : Fin 2) (hc : c = 1),
            Lib.General.Algebra.Determinantal.extCast (by simp [hc])
              (ext2DualFin2Basis (RPoly sh) PUnit.unit) =
            rPolyTensorBasisEquiv sh _ (barWordStepBasis c) (barWordModStepBasis (RPoly sh) c)
              (rPolyTensorTmul 1 ((eqToHom (by simp [hc]) :
                RationalGL2.charModule ℤ (-1) 1 ⟶ _) oneChar)) := by
          rintro c rfl
          change ext2DualFin2Basis (RPoly sh) PUnit.unit =
            rPolyTensorBasisEquiv sh (RationalGL2.charModule ℤ (-1) 1)
              (charModuleBasisR ℤ (-1) 1) (ext2DualFin2Basis (RPoly sh))
              (rPolyTensorTmul 1 (charModuleBasisR ℤ (-1) 1 PUnit.unit))
          rw [rPolyTensorBasisEquiv_tmul, one_smul]
        have ht_step := ht_stepGen (t (Fin.last (n + 1))) ht1
        rw [rPolyTensorMap_tmul, hB, rPolyTensor_zsmul_tmul, rPolyTensor_zsmul_tmul,
          map_zsmul, map_zsmul]
        have hstep := barWordEquiv_tmul_succ sh (n + 1) t 1 rhsLeft rhsRight
        change _ = ((-1 : ℤ) ^ (n + 2)) • (wedge11Sign a0 b0 •
          barWordEquiv sh (n + 2) t (rPolyTensorTmul 1 (rhsLeft ⊗ₜ[ℤ] rhsRight)))
        rw [hstep]
        exact hC.trans (by rw [hbase_cast _ _ hinit i11, ht_step]; rfl)
      · have hC0 : barWordDiffCompTail sh n s t = 0 := by simp [barWordDiffCompTail, htail]
        have hB0 : barWordDiffBTail n s t = 0 := by simp [barWordDiffBTail, htail]
        rw [hC0, hB0, LinearMap.zero_apply, map_zero, rPolyTensorMap_zero]

end BarWordDiffCompatSucc

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
