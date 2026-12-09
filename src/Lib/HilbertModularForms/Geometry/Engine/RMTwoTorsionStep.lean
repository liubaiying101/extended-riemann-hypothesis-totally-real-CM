module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaStruct
import Lib.HilbertModularForms.Geometry.Engine.RMPairingDiag
import Lib.HilbertModularForms.Geometry.Engine.RMPicSqZero
import Lib.HilbertModularForms.Geometry.Engine.RMSpanningArc
import Lib.HilbertModularForms.Geometry.Engine.RMSqZeroTwoNsmul
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.CohenMacaulay.Ring

/-!
# Inductive Step for Two-Torsion Pairing over Finite Local Algebras

Extracts `exists_twoTorsion_pairing_step` from `exists_twoTorsion_pairing_eq_of_finiteLocal`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open CartesianMonoidalCategory Complex IsLocalRing New.ThetaTori New.Variety.ThetaNull

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

lemma exists_twoTorsion_pairing_step [IsNoetherianRing O]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (hpic : RMPicSqZeroBound Xsh)
    {k : Type} [Field k] [IsAlgClosed k] [CharP k 2]
    {x1 : Spec (.of k) ⟶ Xsh.U_sh.toScheme} (hx : xshHasSpanningCoords Xsh x1)
    {B B' : Type} [CommRing B] [CommRing B'] [IsLocalRing B] [IsLocalRing B']
    [Algebra k B] [Algebra k B'] [FiniteDimensional k B] [FiniteDimensional k B']
    (π_B : B →ₐ[k] k) (π_B' : B' →ₐ[k] k)
    (φ : B →ₐ[k] B') (hφ_surj : Function.Surjective φ)
    {a : B} (_ha_ne : a ≠ 0)
    (ha_soc : ∀ m ∈ IsLocalRing.maximalIdeal B, m * a = 0)
    (hker_φ : RingHom.ker φ.toRingHom = Ideal.span {a})
    (hker_sq : ∀ x y : B, φ x = 0 → φ y = 0 → x * y = 0)
    (hker_dim : Module.finrank k (RingHom.ker φ.toRingHom) = 1)
    (_hker_π : RingHom.ker π_B.toRingHom = IsLocalRing.maximalIdeal B)
    (hq : specMap π_B.toRingHom ≫ specMap (algebraMap k B) ≫ x1 = x1)
    (hq' : specMap π_B'.toRingHom ≫ specMap (algebraMap k B') ≫ x1 = x1)
    (h_pb_fac : specMap φ.toRingHom ≫ specMap (algebraMap k B) ≫ x1 = specMap (algebraMap k B') ≫ x1)
    (hq_fac : specMap π_B'.toRingHom ≫ specMap φ.toRingHom = specMap π_B.toRingHom)
    (L₀ : Pic (xshFiber Xsh (specMap (algebraMap k B) ≫ x1)).left)
    (h2L₀ : 2 • L₀ = 0)
    (_hL₀_k : L₀.pull (xshFiberMap Xsh hq).left = 0)
    (he_pb : ∀ L : Pic (xshFiber Xsh (specMap (algebraMap k B) ≫ x1)).left,
      L.pull (xshFiberMap Xsh h_pb_fac).left = 0 →
      L.pull (pullback.fst (xshFiber Xsh (specMap (algebraMap k B) ≫ x1)).hom (specMap φ.toRingHom)) = 0)
    (he_hpic : ∀ L : Pic (xshFiber Xsh (specMap (algebraMap k B) ≫ x1)).left,
      L.pull (xshFiberMap Xsh h_pb_fac).left = 0 →
      L.pull (pullback.map _ _ _ _ (𝟙 Xsh.A_U.left) (specMap φ.toRingHom) (𝟙 _) (by simp) (by simp) :
        ((Over.pullback (specMap φ.toRingHom ≫ specMap (algebraMap k B) ≫ x1)).obj Xsh.A_U).left ⟶
          (xshFiber Xsh (specMap (algebraMap k B) ≫ x1)).left) = 0)
    (h_fib_k_eq : (xshFiberMap Xsh hq').left ≫ (xshFiberMap Xsh h_pb_fac).left =
      (xshFiberMap Xsh hq).left)
    (y' : 𝟙_ (Over (Spec (.of B'))) ⟶ xshFiber Xsh (specMap (algebraMap k B') ≫ x1))
    (hy'2 : (2 : ℕ) • y' = 0)
    (hy'_k : (Over.homMk (specMap π_B'.toRingHom) rfl :
      (Over.map (specMap π_B'.toRingHom)).obj (𝟙_ (Over (Spec (.of k)))) ⟶
        𝟙_ (Over (Spec (.of B')))) ≫ y' = 0)
    (hy'_pair : (xshFiberBundle Xsh (specMap (algebraMap k B') ≫ x1)).picClass.pairing
        (SemiCartesianMonoidalCategory.toUnit (xshFiber Xsh (specMap (algebraMap k B') ≫ x1)) ≫ y')
        (𝟙 (xshFiber Xsh (specMap (algebraMap k B') ≫ x1))) =
      L₀.pull (xshFiberMap Xsh h_pb_fac).left) :
    let q_B := specMap π_B.toRingHom
    let z0 := specMap (algebraMap k B) ≫ x1
    let A_B := xshFiber Xsh z0
    let c₀ := (xshFiberBundle Xsh z0).picClass
    ∃ y : 𝟙_ (Over (Spec (.of B))) ⟶ A_B,
      (2 : ℕ) • y = 0 ∧
      (Over.homMk q_B rfl :
        (Over.map q_B).obj (𝟙_ (Over (Spec (.of k)))) ⟶ 𝟙_ (Over (Spec (.of B)))) ≫ y = 0 ∧
      c₀.pairing (SemiCartesianMonoidalCategory.toUnit A_B ≫ y) (𝟙 A_B) = L₀ := by
  let q_B := specMap π_B.toRingHom
  let q_B' := specMap π_B'.toRingHom
  let z0 := specMap (algebraMap k B) ≫ x1
  let z0' := specMap (algebraMap k B') ≫ x1
  let A_B := xshFiber Xsh z0
  let A_B'_base := xshFiber Xsh z0'
  let c₀ := (xshFiberBundle Xsh z0).picClass
  let ιφ_fib : A_B'_base.left ⟶ A_B.left := (xshFiberMap Xsh h_pb_fac).left
  let L' := L₀.pull ιφ_fib
  let hbc_φ := xshFiberMap_isGroupBaseChange Xsh h_pb_fac
  let y'A : Over.mk (specMap φ.toRingHom) ⟶ A_B :=
    Over.homMk (y'.left ≫ ιφ_fib) (by
      rw [Category.assoc, show ιφ_fib = (xshFiberMap Xsh h_pb_fac).left from rfl,
        Over.w (xshFiberMap Xsh h_pb_fac), Over.map_obj_hom,
        ← Category.assoc y'.left, Over.w y']
      simp [specMap])
  have hy'A_eq : hbc_φ.pointEquiv y' = y'A := by
    apply Over.OverMorphism.ext
    change (y'.left ≫ _) = y'.left ≫ ιφ_fib
    simp [ιφ_fib]
  obtain ⟨V, z, hmem, hchart⟩ := exists_isEtaleChart
    (y'A.left (IsLocalRing.closedPoint B')) (xshFiber_smoothOfRelativeDimension Xsh z0)
  let ψ := CommRingCat.ofHom φ.toRingHom
  have : New.IsSqZeroExt ψ := ⟨hφ_surj, fun ha hb ↦ hker_sq _ _ ha hb⟩
  let l : _ → B := fun j ↦ Classical.choose (hφ_surj (PointFn.ofSection (z j) (.of B') y'A.left))
  have hl : (ψ.hom ∘ l) = (fun s ↦ PointFn.ofSection s (.of B') y'A.left) ∘ z := by
    ext j; exact Classical.choose_spec (hφ_surj (PointFn.ofSection (z j) (.of B') y'A.left))
  obtain ⟨y₀₀_raw, ⟨hy₀₀_red, -⟩, -⟩ := hchart (ψ := ψ) (t := 𝟙 (Spec (.of B)))
    y'A.left l (landsIn_iff_mem.mpr hmem) y'A.w hl
  let y₀₀ : 𝟙_ (Over (Spec (.of B))) ⟶ A_B := Over.homMk y₀₀_raw.left y₀₀_raw.w
  let i_φ : (Over.map (specMap φ.toRingHom)).obj (𝟙_ (Over (Spec (.of B')))) ⟶
      𝟙_ (Over (Spec (.of B))) := Over.homMk (specMap φ.toRingHom) rfl
  have hy₀₀_fib : i_φ ≫ y₀₀ = hbc_φ.pointEquiv y' := by
    rw [hy'A_eq]; exact Over.OverMorphism.ext hy₀₀_red
  have hy₀₀_k : (Over.homMk q_B rfl :
      (Over.map q_B).obj (𝟙_ (Over (Spec (.of k)))) ⟶ 𝟙_ (Over (Spec (.of B)))) ≫ y₀₀ = 0 := by
    apply Over.OverMorphism.ext
    have hy_l : specMap φ.toRingHom ≫ y₀₀.left = y'.left ≫ ιφ_fib := by
      have h := congrArg Over.Hom.left hy₀₀_fib
      rw [hbc_φ.pointEquiv_apply] at h
      exact h
    have hy'_l : q_B' ≫ y'.left =
        (0 : (Over.map q_B').obj (𝟙_ (Over (Spec (.of k)))) ⟶ A_B'_base).left :=
      congrArg Over.Hom.left hy'_k
    have h0_l : (0 : (Over.map q_B').obj (𝟙_ (Over (Spec (.of k)))) ⟶ A_B'_base).left ≫
          ιφ_fib =
        (0 : (Over.map q_B).obj (𝟙_ (Over (Spec (.of k)))) ⟶ A_B).left := by
      have h0_pt : (Over.map (specMap φ.toRingHom)).map
            (0 : (Over.map q_B').obj (𝟙_ (Over (Spec (.of k)))) ⟶ A_B'_base) ≫
          xshFiberMap Xsh h_pb_fac = 0 := by
        rw [← hbc_φ.pointEquiv_apply, map_zero]
      have hl := congrArg Over.Hom.left h0_pt
      have h_z0 : (0 : (Over.map (specMap φ.toRingHom)).obj
            ((Over.map q_B').obj (𝟙_ (Over (Spec (.of k))))) ⟶ A_B).left =
          (0 : (Over.map q_B).obj (𝟙_ (Over (Spec (.of k)))) ⟶ A_B).left := by
        rw [Hom.zero_def, Hom.zero_def, Over.comp_left, Over.comp_left]
        congr 1
      exact hl.trans h_z0
    calc ((Over.homMk q_B rfl :
          (Over.map q_B).obj (𝟙_ (Over (Spec (.of k)))) ⟶ 𝟙_ (Over (Spec (.of B)))) ≫
          y₀₀).left
        = q_B ≫ y₀₀.left := rfl
      _ = q_B' ≫ specMap φ.toRingHom ≫ y₀₀.left := by
          dsimp only [q_B, q_B']; rw [← hq_fac, Category.assoc]
      _ = (q_B' ≫ y'.left) ≫ ιφ_fib := by rw [hy_l, ← Category.assoc]
      _ = (0 : (Over.map q_B).obj (𝟙_ (Over (Spec (.of k)))) ⟶ A_B).left := by
          rw [hy'_l, h0_l]
  have hy₀₀_inf : New.IsInfinitesimal ψ ((2 : ℕ) • y₀₀) := by
    change (Over.homMk (Spec.map ψ) : Over.mk (Spec.map ψ ≫ 𝟙 _) ⟶ Over.mk (𝟙 _)) ≫
        ((2 : ℕ) • y₀₀) = 0
    rw [comp_nsmul]
    have h_eq : (Over.homMk (Spec.map ψ) : Over.mk (Spec.map ψ ≫ 𝟙 _) ⟶ Over.mk (𝟙 _)) ≫ y₀₀ =
        (Over.homMk (U := Over.mk (Spec.map ψ ≫ 𝟙 _))
          (V := (Over.map (specMap φ.toRingHom)).obj (𝟙_ _)) (𝟙 _) (by
            change 𝟙 _ ≫ 𝟙 _ ≫ specMap φ.toRingHom = _
            rw [Category.id_comp, Category.id_comp]; rfl)) ≫
          i_φ ≫ y₀₀ := by
      apply Over.OverMorphism.ext
      dsimp [ψ, i_φ, specMap]
      erw [Category.id_comp]
      rfl
    rw [h_eq, hy₀₀_fib, ← comp_nsmul, ← map_nsmul, hy'2, map_zero,
      AddMonObj.comp_zero]
  have h2B_zero : ((2 : ℕ) : B) = 0 := by
    rw [← map_natCast (algebraMap k B) 2, CharP.cast_eq_zero k 2, map_zero]
  have h4y₀₀ : (2 : ℕ) • ((2 : ℕ) • y₀₀) = 0 :=
    hy₀₀_inf.nsmul_eq_zero (xshFiber_smoothOfRelativeDimension Xsh z0) (𝟙 _) h2B_zero
  let L : Pic A_B.left :=
    c₀.pairing (SemiCartesianMonoidalCategory.toUnit A_B ≫ y₀₀) (𝟙 A_B) - L₀
  have hL_fib : L.pull ιφ_fib = 0 := by
    dsimp only [L]
    rw [map_sub]
    have h_pair_pb :
        (c₀.pairing (SemiCartesianMonoidalCategory.toUnit A_B ≫ y₀₀) (𝟙 A_B)).pull ιφ_fib =
          (xshFiberBundle Xsh z0').picClass.pairing
            (SemiCartesianMonoidalCategory.toUnit A_B'_base ≫ y') (𝟙 A_B'_base) := by
      let j_φ : (Over.map (specMap φ.toRingHom)).obj A_B'_base ⟶ A_B :=
        Over.homMk ιφ_fib (Over.w (xshFiberMap Xsh h_pb_fac))
      have h_comp_y :
          j_φ ≫ (SemiCartesianMonoidalCategory.toUnit A_B ≫ y₀₀) =
            (Over.map (specMap φ.toRingHom)).map
                (SemiCartesianMonoidalCategory.toUnit A_B'_base ≫ y') ≫
              xshFiberMap Xsh h_pb_fac := by
        apply Over.OverMorphism.ext
        have hy_l := congrArg Over.Hom.left hy₀₀_fib
        simp only [Over.comp_left, Over.toUnit_left] at hy_l ⊢
        change ιφ_fib ≫ A_B.hom ≫ y₀₀.left =
          (A_B'_base.hom ≫ ((Over.map (specMap φ.toRingHom)).map y').left) ≫ ιφ_fib
        rw [← Category.assoc ιφ_fib, Over.w (xshFiberMap Xsh h_pb_fac), Over.map_obj_hom,
          Category.assoc, Category.assoc]
        rw [hbc_φ.pointEquiv_apply, Over.comp_left] at hy_l
        exact congrArg (A_B'_base.hom ≫ ·) hy_l
      have h_comp_id :
          j_φ = (Over.map (specMap φ.toRingHom)).map (𝟙 A_B'_base) ≫ xshFiberMap Xsh h_pb_fac := by
        apply Over.OverMorphism.ext; simp [j_φ, ιφ_fib]
      have h_pb_eq (u : A_B'_base ⟶ A_B'_base) :
          c₀.atPoint (hbc_φ.pointEquiv u) =
            (xshFiberBundle Xsh z0').picClass.atPoint u := by
        rw [hbc_φ.pointEquiv_apply, Pic.atPoint, Pic.atPoint, Over.comp_left,
          Over.map_map_left, Pic.pull_comp]
        dsimp only [c₀]
        rw [show (xshFiberBundle Xsh z0).picClass.pull (xshFiberMap Xsh h_pb_fac).left =
            ((xshFiberBundle Xsh z0).pull (xshFiberMap Xsh h_pb_fac).left).picClass from
            (Pic.pull_picClass ..).symm,
          xshFiberBundle_pull Xsh h_pb_fac]
      have h1 : (c₀.pairing (SemiCartesianMonoidalCategory.toUnit A_B ≫ y₀₀) (𝟙 A_B)).pull ιφ_fib =
          c₀.pairing (j_φ ≫ (SemiCartesianMonoidalCategory.toUnit A_B ≫ y₀₀)) j_φ := by
        simp only [Pic.pairing, Pic.atPoint, map_add, map_sub, ← Pic.pull_comp,
          ← show j_φ.left = ιφ_fib from rfl, ← Over.comp_left, AddMonObj.comp_add,
          AddMonObj.comp_zero, Category.comp_id]
      rw [h1, h_comp_y, h_comp_id]
      simp only [Pic.pairing, ← hbc_φ.pointEquiv_apply, ← map_add hbc_φ.pointEquiv,
        ← map_zero hbc_φ.pointEquiv, h_pb_eq]
    change (xshFiberBundle Xsh z0').picClass.pairing
      (SemiCartesianMonoidalCategory.toUnit A_B'_base ≫ y') (𝟙 A_B'_base) = L' at hy'_pair
    rw [h_pair_pb, hy'_pair, sub_self]
  have hL_pb : L.pull (pullback.fst A_B.hom (specMap φ.toRingHom)) = 0 := he_pb L hL_fib
  have h2L : 2 • L = 0 :=
    two_nsmul_eq_zero_of_pull_sqZero_charTwo φ hφ_surj hker_sq L hL_pb
  have h_pair_2y :
      c₀.pairing (SemiCartesianMonoidalCategory.toUnit A_B ≫ ((2 : ℕ) • y₀₀)) (𝟙 A_B) = 0 := by
    have h_nat : SemiCartesianMonoidalCategory.toUnit A_B ≫ ((2 : ℕ) • y₀₀) =
        (2 : ℕ) • (SemiCartesianMonoidalCategory.toUnit A_B ≫ y₀₀) := by
      rw [comp_nsmul]
    rw [h_nat, (xshFiberBundle_parallelogram Xsh z0).pairing_nsmul_left]
    have hsub : c₀.pairing (SemiCartesianMonoidalCategory.toUnit A_B ≫ y₀₀) (𝟙 A_B) = L₀ + L := by
      dsimp [L]; abel
    rw [hsub, smul_add, h2L₀, h2L, add_zero]
  have h2y₀₀ : (2 : ℕ) • y₀₀ = 0 := by
    have : IsArtinianRing B := IsArtinianRing.of_finite k B
    have : IsNoetherianRing B := inferInstance
    refine xsh_eq_zero_of_pairing_eq_zero hT Xsh hx (b := specMap (algebraMap k B))
      ((2 : ℕ) • y₀₀) 1 (𝟙 (Spec (.of B))) ?_ fun T u w ↦ ?_
    · have h_id_1 : (Over.homMk (U := Over.mk (𝟙 (Spec (.of B)) ≫ 𝟙 (Spec (.of B))))
          (V := Over.mk (𝟙 (Spec (.of B)))) (𝟙 (Spec (.of B))) (by simp)) ≫
            ((2 : ℕ) • y₀₀) =
          (2 : ℕ) • y₀₀ :=
        Over.OverMorphism.ext (Category.id_comp _)
      rw [pow_one, h_id_1]
      exact h4y₀₀
    · have hu_eq : u ≫ ((2 : ℕ) • y₀₀) =
          SemiCartesianMonoidalCategory.toUnit T ≫ ((2 : ℕ) • y₀₀) :=
        congrArg (· ≫ ((2 : ℕ) • y₀₀)) (Over.OverMorphism.ext (by
          have hu := u.w
          have ht := (SemiCartesianMonoidalCategory.toUnit T).w
          dsimp only [Over.tensorUnit_left, Over.tensorUnit_hom, Over.mk_hom] at hu ht ⊢
          erw [Category.comp_id] at hu ht
          exact hu.trans ht.symm))
      have hw_pull :
          c₀.pairing (SemiCartesianMonoidalCategory.toUnit T ≫ ((2 : ℕ) • y₀₀)) w =
            (c₀.pairing (SemiCartesianMonoidalCategory.toUnit A_B ≫ ((2 : ℕ) • y₀₀))
              (𝟙 A_B)).pull w.left := by
        have h1 : w ≫ SemiCartesianMonoidalCategory.toUnit A_B =
            SemiCartesianMonoidalCategory.toUnit T := Subsingleton.elim _ _
        have h2 : w ≫ (SemiCartesianMonoidalCategory.toUnit A_B ≫ ((2 : ℕ) • y₀₀) + 𝟙 A_B) =
            SemiCartesianMonoidalCategory.toUnit T ≫ ((2 : ℕ) • y₀₀) + w := by
          rw [AddMonObj.comp_add, ← Category.assoc, h1, Category.comp_id]
        have h3 : w ≫ (SemiCartesianMonoidalCategory.toUnit A_B ≫ ((2 : ℕ) • y₀₀)) =
            SemiCartesianMonoidalCategory.toUnit T ≫ ((2 : ℕ) • y₀₀) := by
          rw [← Category.assoc, h1]
        have h_id_w : w ≫ 𝟙 A_B = w := Category.comp_id w
        have h_z_w : w ≫ (0 : A_B ⟶ A_B) = 0 := AddMonObj.comp_zero w
        simp only [Pic.pairing, Pic.atPoint, map_add, map_sub, ← Pic.pull_comp,
          ← Over.comp_left, h2, h3, h_id_w, h_z_w]
      rw [hu_eq, hw_pull, h_pair_2y, map_zero]
  have hL_hpic := he_hpic L hL_fib
  obtain ⟨δ, hδ2, hδ_pair⟩ := hpic k x1 B B' φ hφ_surj hker_sq hker_dim
    (specMap (algebraMap k B)) rfl L h2L hL_hpic
  have hL_eq_sub : L = L₀ - c₀.pairing (SemiCartesianMonoidalCategory.toUnit A_B ≫ y₀₀) (𝟙 A_B) := by
    have h2L' : L + L = 0 := by simpa [two_nsmul] using h2L
    dsimp [L] at h2L' ⊢
    rw [← zero_add (L₀ - c₀.pairing (SemiCartesianMonoidalCategory.toUnit A_B ≫ y₀₀) (𝟙 A_B)),
      ← h2L']
    abel
  have hδ_pair' : c₀.pairing (SemiCartesianMonoidalCategory.toUnit A_B ≫ δ) (𝟙 A_B) = L := by
    simpa [c₀, xshFiberBundle] using hδ_pair
  have hL_k : L.pull (xshFiberMap Xsh hq).left = 0 := by
    rw [← h_fib_k_eq, Pic.pull_comp, hL_fib, map_zero]
  have hδ_k : (Over.homMk q_B rfl :
      (Over.map q_B).obj (𝟙_ (Over (Spec (.of k)))) ⟶ 𝟙_ (Over (Spec (.of B)))) ≫ δ = 0 := by
    let hbc_k := xshFiberMap_isGroupBaseChange Xsh hq
    let δ_k : 𝟙_ (Over (Spec (.of k))) ⟶ xshFiber Xsh x1 :=
      hbc_k.pointEquiv.symm (Over.homMk (U := (Over.map q_B).obj (𝟙_ (Over (Spec (.of k)))))
        (V := 𝟙_ (Over (Spec (.of B)))) q_B (by simp) ≫ δ)
    have h2δ_k : (2 : ℕ) • δ_k = 0 := by
      dsimp only [δ_k]; rw [← map_nsmul, ← comp_nsmul, hδ2, AddMonObj.comp_zero, map_zero]
    have hδ_k_pair :
        (xshFiberBundle Xsh x1).picClass.pairing
          (SemiCartesianMonoidalCategory.toUnit (xshFiber Xsh x1) ≫ δ_k)
          (𝟙 (xshFiber Xsh x1)) = 0 := by
      have h1 := congrArg (Pic.pull (xshFiberMap Xsh hq).left) hδ_pair'
      rw [hL_k] at h1
      have h_pb_k (u : xshFiber Xsh x1 ⟶ xshFiber Xsh x1) :
          c₀.atPoint (hbc_k.pointEquiv u) =
            (xshFiberBundle Xsh x1).picClass.atPoint u := by
        rw [hbc_k.pointEquiv_apply, Pic.atPoint, Pic.atPoint, Over.comp_left,
          Over.map_map_left, Pic.pull_comp]
        dsimp only [c₀]
        rw [show (xshFiberBundle Xsh z0).picClass.pull (xshFiberMap Xsh hq).left =
            ((xshFiberBundle Xsh z0).pull (xshFiberMap Xsh hq).left).picClass from
            (Pic.pull_picClass ..).symm,
          xshFiberBundle_pull Xsh hq]
      have h_δ_eq : (Over.map q_B).map δ_k ≫ xshFiberMap Xsh hq =
          Over.homMk q_B rfl ≫ δ := by
        change hbc_k.pointEquiv δ_k = _; exact hbc_k.pointEquiv.apply_symm_apply _
      let j_k : (Over.map (specMap π_B.toRingHom)).obj (xshFiber Xsh x1) ⟶ A_B :=
        Over.homMk (xshFiberMap Xsh hq).left (Over.w (xshFiberMap Xsh hq))
      have h_comp_δ :
          j_k ≫ (SemiCartesianMonoidalCategory.toUnit A_B ≫ δ) =
            (Over.map (specMap π_B.toRingHom)).map
                (SemiCartesianMonoidalCategory.toUnit (xshFiber Xsh x1) ≫ δ_k) ≫
              xshFiberMap Xsh hq := by
        apply Over.OverMorphism.ext
        have hδ_l := congrArg Over.Hom.left h_δ_eq
        change ((Over.map q_B).map δ_k).left ≫ (xshFiberMap Xsh hq).left = q_B ≫ δ.left at hδ_l
        simp only [Over.comp_left, Over.toUnit_left]
        change (xshFiberMap Xsh hq).left ≫ A_B.hom ≫ δ.left =
          ((xshFiber Xsh x1).hom ≫ ((Over.map q_B).map δ_k).left) ≫ (xshFiberMap Xsh hq).left
        rw [← Category.assoc (xshFiberMap Xsh hq).left, Over.w (xshFiberMap Xsh hq),
          Over.map_obj_hom, Category.assoc, Category.assoc]
        exact congrArg ((xshFiber Xsh x1).hom ≫ ·) hδ_l.symm
      have h_comp_id_k :
          j_k = (Over.map (specMap π_B.toRingHom)).map (𝟙 (xshFiber Xsh x1)) ≫
            xshFiberMap Xsh hq := by
        apply Over.OverMorphism.ext; simp [j_k]
      have h2 : (c₀.pairing (SemiCartesianMonoidalCategory.toUnit A_B ≫ δ) (𝟙 A_B)).pull
            (xshFiberMap Xsh hq).left =
          (xshFiberBundle Xsh x1).picClass.pairing
            (SemiCartesianMonoidalCategory.toUnit (xshFiber Xsh x1) ≫ δ_k)
            (𝟙 (xshFiber Xsh x1)) := by
        have h_pull : (c₀.pairing (SemiCartesianMonoidalCategory.toUnit A_B ≫ δ) (𝟙 A_B)).pull
              (xshFiberMap Xsh hq).left =
            c₀.pairing (j_k ≫ (SemiCartesianMonoidalCategory.toUnit A_B ≫ δ)) j_k := by
          simp only [Pic.pairing, Pic.atPoint, map_add, map_sub, ← Pic.pull_comp,
            ← show j_k.left = (xshFiberMap Xsh hq).left from rfl, ← Over.comp_left,
            AddMonObj.comp_add, AddMonObj.comp_zero, Category.comp_id]
        rw [h_pull, h_comp_δ, h_comp_id_k]
        simp only [Pic.pairing, ← hbc_k.pointEquiv_apply, ← map_add hbc_k.pointEquiv,
          ← map_zero hbc_k.pointEquiv, h_pb_k]
      exact h2.symm.trans h1
    have h_δ_k_zero : δ_k = 0 := by
      obtain ⟨_, hθ⟩ := exists_xsh_isThetaStructure hT Xsh x1
        (isGroupBaseChange_counit (O := 𝓞 F) x1)
      obtain ⟨h_const, h_span⟩ := xsh_hasSpanningCoords_of_eq Xsh hx (Category.id_comp x1)
      have h_card : Nat.card (RMLevelIndex P e (r * r * n)) • δ_k = 0 :=
        hθ.card_nsmul_eq_zero_of_isTranslationLift h_const h_span
          (Xsh.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) x1).isPullback)
          (exists_isTranslationLift_iff.mpr hδ_k_pair).choose_spec
      have h_odd := (xsh_odd_and_not_dvd_card hT Xsh x1).1
      exact (nsmul_eq_zero_iff_of_coprime h_odd.coprime_two_left).mp ⟨h2δ_k, h_card⟩
    exact hbc_k.pointEquiv.symm.injective (h_δ_k_zero.trans (map_zero hbc_k.pointEquiv.symm).symm)
  have hL_transl : L.pull (translation y₀₀).left = L :=
    pic_pull_translation_eq_of_pull_sqZero π_B φ hφ_surj hker_φ ha_soc y₀₀ hy₀₀_k L hL_pb
  refine ⟨y₀₀ + δ, by rw [smul_add, h2y₀₀, hδ2, add_zero],
    by rw [comp_add, hy₀₀_k, hδ_k, add_zero], ?_⟩
  have h_c0_tr : c₀.pull (translation δ).left = c₀ + L := by
    rw [← hδ_pair', pairing_toUnit_comp_eq_sub]; abel
  rw [pairing_toUnit_comp_eq_sub, ← translation_add, Over.comp_left,
    Pic.pull_comp, h_c0_tr, map_add, hL_transl, add_sub_right_comm,
    show c₀.pull (translation y₀₀).left - c₀ =
      c₀.pairing (SemiCartesianMonoidalCategory.toUnit A_B ≫ y₀₀) (𝟙 A_B) from
      (pairing_toUnit_comp_eq_sub c₀ y₀₀).symm,
    hL_eq_sub]
  abel

end Lib.HilbertModularForms.Geometry.Engine
