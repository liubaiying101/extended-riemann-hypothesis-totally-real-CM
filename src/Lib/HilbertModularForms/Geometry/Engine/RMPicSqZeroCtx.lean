module

public import Lib.HilbertModularForms.Geometry.Engine.RMActCoordPull
public import Lib.HilbertModularForms.Geometry.Engine.RMSqZeroTwoNsmul
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma

/-!
# Setup and Refined Line Bundle for Square-Zero Picard Translation

Extracts `PicSqZeroData`, `picSqZeroMRef`, and `picSqZeroMRef_picClass` from
`pic_pull_translation_eq_of_pull_sqZero`.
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

structure PicSqZeroData
    {k : Type} [Field k]
    {B B' : Type} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
    [IsLocalRing B] [Nontrivial B'] [FiniteDimensional k B]
    (π_B : B →ₐ[k] k) (φ : B →ₐ[k] B') (hφ_surj : Function.Surjective φ)
    {a : B} (hker : RingHom.ker φ.toRingHom = Ideal.span {a})
    (ha_soc : ∀ m ∈ IsLocalRing.maximalIdeal B, m * a = 0)
    {A_B : Over (Spec (.of B))} [AddObj A_B]
    (y₀ : 𝟙_ (Over (Spec (.of B))) ⟶ A_B)
    (hy₀_k : (Over.homMk (specMap π_B.toRingHom) rfl :
      (Over.map (specMap π_B.toRingHom)).obj (𝟙_ _) ⟶ 𝟙_ _) ≫ y₀ = 0)
    (L : Pic A_B.left) where
  hker_π : RingHom.ker π_B.toRingHom = IsLocalRing.maximalIdeal B
  hker_sq : ∀ x y : B, x ∈ RingHom.ker φ.toRingHom → y ∈ RingHom.ker φ.toRingHom → x * y = 0
  h_mod_k : ∀ {C : CommRingCat} (t : Spec C ⟶ A_B.left),
    (∀ m ∈ IsLocalRing.maximalIdeal B, (Spec.preimage (t ≫ A_B.hom)).hom m = 0) →
    t ≫ (translation y₀).left = t
  h_pre_open : ∀ U : A_B.left.Opens, (translation y₀).left ⁻¹ᵁ U = U
  κ : Type
  M : LineBundle A_B.left κ
  hL_eq : M.picClass = L
  u : κ → PointFn ((Over.pullback (specMap φ.toRingHom)).obj A_B).left
  hu : (M.pull (pullback.fst A_B.hom (specMap φ.toRingHom))).IsFrame u
  cov_i : A_B.left → κ
  hcov_i : ∀ x, x ∈ M.opens (cov_i x)
  V : A_B.left → A_B.left.Opens
  hV_aff : ∀ x, IsAffineOpen (V x)
  hV_mem : ∀ x, x ∈ V x
  hV_le : ∀ x, V x ≤ M.opens (cov_i x)
  hV_cov : TopologicalSpace.IsOpenCover V
  u_fun : ∀ x, Γ(A_B.left, V x)
  hu_unit : ∀ x, IsUnit (u_fun x)
  hu_eq : ∀ x, Ideal.Quotient.mk (Ideal.map (Spec.preimage ((hV_aff x).fromSpec ≫ A_B.hom)).hom
      (RingHom.ker φ.toRingHom)) (u_fun x) =
    u (cov_i x) _ (sqZeroPullbackLift φ.toRingHom hφ_surj (hV_aff x).fromSpec)
  inv_u : ∀ x, Γ(A_B.left, V x)
  h_inv_mul : ∀ x, inv_u x * u_fun x = 1
  h_mul_inv : ∀ x, u_fun x * inv_u x = 1

def mkPicSqZeroData
    {k : Type} [Field k]
    {B B' : Type} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
    [IsLocalRing B] [Nontrivial B'] [FiniteDimensional k B]
    (π_B : B →ₐ[k] k) (φ : B →ₐ[k] B') (hφ_surj : Function.Surjective φ)
    {a : B} (hker : RingHom.ker φ.toRingHom = Ideal.span {a})
    (ha_soc : ∀ m ∈ IsLocalRing.maximalIdeal B, m * a = 0)
    {A_B : Over (Spec (.of B))} [AddObj A_B]
    (y₀ : 𝟙_ (Over (Spec (.of B))) ⟶ A_B)
    (hy₀_k : (Over.homMk (specMap π_B.toRingHom) rfl :
      (Over.map (specMap π_B.toRingHom)).obj (𝟙_ _) ⟶ 𝟙_ _) ≫ y₀ = 0)
    (L : Pic A_B.left)
    (hL_red :
      let A_B' := (Over.pullback (specMap φ.toRingHom)).obj A_B
      let ιφ : A_B'.left ⟶ A_B.left := pullback.fst A_B.hom (specMap φ.toRingHom)
      L.pull ιφ = 0) :
    PicSqZeroData π_B φ hφ_surj hker ha_soc y₀ hy₀_k L := by
  let q_B := specMap π_B.toRingHom
  have hker_π : RingHom.ker π_B.toRingHom = IsLocalRing.maximalIdeal B :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective π_B.toRingHom
      fun x ↦ ⟨algebraMap k B x, by simp⟩)
  have ha_mem_max : a ∈ IsLocalRing.maximalIdeal B := by
    by_contra hnu
    have hua : IsUnit a := IsLocalRing.notMem_maximalIdeal.mp hnu
    have h0 : φ a = 0 := by
      rw [← RingHom.mem_ker]; change a ∈ RingHom.ker φ.toRingHom
      rw [hker]; exact Ideal.subset_span rfl
    exact (hua.map φ.toRingHom).ne_zero h0
  have ha_sq : a * a = 0 := ha_soc a ha_mem_max
  have hker_sq : ∀ x y : B, x ∈ RingHom.ker φ.toRingHom → y ∈ RingHom.ker φ.toRingHom → x * y = 0 := by
    intro x y hx hy
    rw [hker, Ideal.mem_span_singleton] at hx hy
    obtain ⟨c₁, rfl⟩ := hx; obtain ⟨c₂, rfl⟩ := hy
    calc (a * c₁) * (a * c₂) = c₁ * c₂ * (a * a) := by ring
      _ = 0 := by rw [ha_sq, mul_zero]
  have hmax_nilp : ∃ N : ℕ, IsLocalRing.maximalIdeal B ^ N = ⊥ :=
    finiteLocal_maximalIdeal_pow_eq_bot π_B
  have h_mod_k : ∀ {C : CommRingCat} (t : Spec C ⟶ A_B.left),
      (∀ m ∈ IsLocalRing.maximalIdeal B, (Spec.preimage (t ≫ A_B.hom)).hom m = 0) →
      t ≫ (translation y₀).left = t := by
    intro C t hM
    let r_B := Spec.preimage (t ≫ A_B.hom)
    let hker' : RingHom.ker π_B.toRingHom ≤ RingHom.ker r_B.hom := fun x hx ↦ hM x (hker_π ▸ hx)
    let χ : k →+* C :=
      ringHomLiftOfSurj π_B.toRingHom (fun x ↦ ⟨algebraMap k B x, by simp⟩) r_B.hom hker'
    have htA : t ≫ A_B.hom = specMap χ ≫ q_B := by
      rw [← Spec.map_preimage (t ≫ A_B.hom)]
      dsimp only [q_B, specMap]; rw [← Spec.map_comp]; congr 1
      apply CommRingCat.hom_ext; ext b
      exact (ringHomLiftOfSurj_comp_apply π_B.toRingHom (fun x ↦ ⟨algebraMap k B x, by simp⟩)
        r_B.hom hker' b).symm
    let t_over : Over.mk (specMap χ ≫ q_B) ⟶ A_B := Over.homMk t htA
    have htr : t_over ≫ translation y₀ = t_over := by
      rw [translation, comp_add, Category.comp_id]
      have hz : t_over ≫ SemiCartesianMonoidalCategory.toUnit A_B ≫ y₀ = 0 := by
        let i_k : Over.mk (specMap χ ≫ q_B) ⟶ (Over.map q_B).obj (𝟙_ (Over (Spec (.of k)))) :=
          Over.homMk (specMap χ) (by simp)
        have h_eq : t_over ≫ SemiCartesianMonoidalCategory.toUnit A_B =
            i_k ≫ (Over.homMk (U := (Over.map q_B).obj (𝟙_ _)) (V := 𝟙_ _) q_B (by simp)) := by
          apply Over.OverMorphism.ext; simp [i_k]
        rw [← Category.assoc t_over, h_eq, Category.assoc, hy₀_k, AddMonObj.comp_zero]
      rw [hz, add_zero]
    exact congrArg Over.Hom.left htr
  have h_pt_id (x : A_B.left) : (translation y₀).left x = x := by
    let K := A_B.left.residueField x
    let t₀ := A_B.left.fromSpecResidueField x
    have h_nilp (m : B) (hm : m ∈ IsLocalRing.maximalIdeal B) :
        (Spec.preimage (t₀ ≫ A_B.hom)).hom m = 0 := by
      obtain ⟨N, hN⟩ := hmax_nilp
      have hmN : m ^ N = 0 := by rw [← Ideal.mem_bot, ← hN]; exact Ideal.pow_mem_pow hm N
      by_contra hne
      exact pow_ne_zero N hne (by rw [← map_pow, hmN, map_zero])
    have ht₀ := h_mod_k t₀ h_nilp
    have h1 := congrArg (fun g : Spec K ⟶ A_B.left ↦ g (IsLocalRing.closedPoint K)) ht₀
    change (translation y₀).left (A_B.left.fromSpecResidueField x (IsLocalRing.closedPoint _)) =
      A_B.left.fromSpecResidueField x (IsLocalRing.closedPoint _) at h1
    rwa [@Scheme.fromSpecResidueField_apply A_B.left x (IsLocalRing.closedPoint _)] at h1
  have h_pre_open (U : A_B.left.Opens) : (translation y₀).left ⁻¹ᵁ U = U := by
    ext x; change (translation y₀).left x ∈ U ↔ x ∈ U; rw [h_pt_id x]
  let A_B' := (Over.pullback (specMap φ.toRingHom)).obj A_B
  let ιφ : A_B'.left ⟶ A_B.left := pullback.fst A_B.hom (specMap φ.toRingHom)
  have h_red : L.pull ιφ = 0 := hL_red
  let κ := (L.exists_picClass_eq).choose
  let M : LineBundle A_B.left κ := (L.exists_picClass_eq).choose_spec.choose
  have hL_eq : M.picClass = L := (L.exists_picClass_eq).choose_spec.choose_spec
  have h_ex_u : ∃ u : κ → PointFn A_B'.left, (M.pull ιφ).IsFrame u :=
    exists_isFrame_of_picClass_eq_zero (by rw [← Pic.pull_picClass, hL_eq]; exact h_red)
  let u := h_ex_u.choose
  have hu : (M.pull ιφ).IsFrame u := h_ex_u.choose_spec
  have hcov_ex (x : A_B.left) : ∃ i : κ, x ∈ M.opens i :=
    TopologicalSpace.Opens.mem_iSup.mp (M.cover.ge (Set.mem_univ x))
  let cov_i (x : A_B.left) : κ := (hcov_ex x).choose
  have hcov_i (x : A_B.left) : x ∈ M.opens (cov_i x) := (hcov_ex x).choose_spec
  let aff_ch (x : A_B.left) := exists_isAffineOpen_mem_and_subset (hcov_i x)
  let V (x : A_B.left) : A_B.left.Opens := (aff_ch x).choose
  have hV_aff (x : A_B.left) : IsAffineOpen (V x) := (aff_ch x).choose_spec.1
  have hV_mem (x : A_B.left) : x ∈ V x := (aff_ch x).choose_spec.2.1
  have hV_le (x : A_B.left) : V x ≤ M.opens (cov_i x) := (aff_ch x).choose_spec.2.2
  have hV_cov : TopologicalSpace.IsOpenCover V :=
    eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hV_mem x⟩
  have h_lift_unit (x : A_B.left) :
      ∃ u_x : Γ(A_B.left, V x), IsUnit u_x ∧
        Ideal.Quotient.mk (Ideal.map (Spec.preimage ((hV_aff x).fromSpec ≫ A_B.hom)).hom
            (RingHom.ker φ.toRingHom)) u_x =
          u (cov_i x) _ (sqZeroPullbackLift φ.toRingHom hφ_surj (hV_aff x).fromSpec) := by
    let t_x := (hV_aff x).fromSpec
    let I_x := Ideal.map (Spec.preimage (t_x ≫ A_B.hom)).hom (RingHom.ker φ.toRingHom)
    obtain ⟨u_x, hu_x⟩ := Ideal.Quotient.mk_surjective
      (u (cov_i x) _ (sqZeroPullbackLift φ.toRingHom hφ_surj t_x))
    have ht_in : LandsIn (sqZeroPullbackLift φ.toRingHom hφ_surj t_x) ((M.pull ιφ).opens (cov_i x)) := by
      change LandsIn (sqZeroPullbackLift φ.toRingHom hφ_surj t_x ≫ ιφ) (M.opens (cov_i x))
      rw [sqZeroPullbackLift_fst]
      exact ((landsIn_fromSpec (hV_aff x) (𝟙 _)).mono (hV_le x)).comp _
    obtain ⟨b', hb'⟩ := (hu.2 (cov_i x) _ _ ht_in).exists_right_inv
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
    have hε : u_x * b - 1 ∈ I_x := Ideal.Quotient.eq.mp (by rw [map_mul, hu_x, hb', map_one])
    have hε2 : (u_x * b - 1) * (u_x * b - 1) = 0 :=
      sqZero_quotient_ideal_map_mul_eq_zero _ hker_sq _ _ hε hε
    exact ⟨u_x, IsUnit.of_mul_eq_one (b * (2 - u_x * b)) (by linear_combination -hε2), hu_x⟩
  let u_fun (x : A_B.left) := (h_lift_unit x).choose
  have hu_unit (x : A_B.left) : IsUnit (u_fun x) := (h_lift_unit x).choose_spec.1
  have hu_eq (x : A_B.left) := (h_lift_unit x).choose_spec.2
  let inv_u (x : A_B.left) : Γ(A_B.left, V x) := ((hu_unit x).unit⁻¹ : Γ(A_B.left, V x)ˣ).val
  exact ⟨hker_π, hker_sq, h_mod_k, h_pre_open, κ, M, hL_eq, u, hu, cov_i, hcov_i,
    V, hV_aff, hV_mem, hV_le, hV_cov, u_fun, hu_unit, hu_eq, inv_u,
    fun x ↦ (hu_unit x).unit.inv_mul, fun x ↦ (hu_unit x).unit.mul_inv⟩

def picSqZeroMRef
    {k : Type} [Field k]
    {B B' : Type} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
    [IsLocalRing B] [Nontrivial B'] [FiniteDimensional k B]
    {π_B : B →ₐ[k] k} {φ : B →ₐ[k] B'} {hφ_surj : Function.Surjective φ}
    {a : B} {hker : RingHom.ker φ.toRingHom = Ideal.span {a}}
    {ha_soc : ∀ m ∈ IsLocalRing.maximalIdeal B, m * a = 0}
    {A_B : Over (Spec (.of B))} [AddObj A_B]
    {y₀ : 𝟙_ (Over (Spec (.of B))) ⟶ A_B}
    {hy₀_k : (Over.homMk (specMap π_B.toRingHom) rfl :
      (Over.map (specMap π_B.toRingHom)).obj (𝟙_ _) ⟶ 𝟙_ _) ≫ y₀ = 0}
    {L : Pic A_B.left}
    (D : PicSqZeroData π_B φ hφ_surj hker ha_soc y₀ hy₀_k L) :
    LineBundle A_B.left A_B.left where
  opens := D.V
  cover := D.hV_cov
  transition x y :=
    PointFn.ofSection (D.inv_u x) * D.M.transition (D.cov_i x) (D.cov_i y) *
      PointFn.ofSection (D.u_fun y)
  regular x y :=
    ((((PointFn.isRegularOn_ofSection (D.inv_u x)).mono (inf_le_left (a := D.V x) (b := D.V y))).mul
      ((D.M.regular (D.cov_i x) (D.cov_i y)).mono (inf_le_inf (D.hV_le x) (D.hV_le y)))).mul
      ((PointFn.isRegularOn_ofSection (D.u_fun y)).mono (inf_le_right (a := D.V x) (b := D.V y)))).mono
      (le_inf (le_inf le_rfl le_rfl) le_rfl)
  transition_self x C t hx := by
    simp only [Pi.mul_apply, D.M.transition_self (D.cov_i x) C t (hx.mono (D.hV_le x)), mul_one,
      PointFn.ofSection_eq hx, ← map_mul, D.h_inv_mul x, map_one]
  transition_trans x y z C t hx hy hz := by
    simp only [Pi.mul_apply, PointFn.ofSection_eq hx, PointFn.ofSection_eq hy,
      PointFn.ofSection_eq hz]
    have htr := D.M.transition_trans (D.cov_i x) (D.cov_i y) (D.cov_i z) C t
      (hx.mono (D.hV_le x)) (hy.mono (D.hV_le y)) (hz.mono (D.hV_le z))
    have hy1 : (PointFn.evalSection t hy).hom (D.u_fun y) *
        (PointFn.evalSection t hy).hom (D.inv_u y) = 1 := by
      rw [← map_mul, D.h_mul_inv y, map_one]
    calc ((PointFn.evalSection t hx).hom (D.inv_u x) * D.M.transition (D.cov_i x) (D.cov_i y) C t *
          (PointFn.evalSection t hy).hom (D.u_fun y)) *
          ((PointFn.evalSection t hy).hom (D.inv_u y) * D.M.transition (D.cov_i y) (D.cov_i z) C t *
          (PointFn.evalSection t hz).hom (D.u_fun z))
        = (PointFn.evalSection t hx).hom (D.inv_u x) *
            (D.M.transition (D.cov_i x) (D.cov_i y) C t *
              D.M.transition (D.cov_i y) (D.cov_i z) C t) *
            (PointFn.evalSection t hz).hom (D.u_fun z) *
            ((PointFn.evalSection t hy).hom (D.u_fun y) *
              (PointFn.evalSection t hy).hom (D.inv_u y)) := by ring
      _ = (PointFn.evalSection t hx).hom (D.inv_u x) * D.M.transition (D.cov_i x) (D.cov_i z) C t *
            (PointFn.evalSection t hz).hom (D.u_fun z) := by rw [htr, hy1, mul_one]

lemma picSqZeroMRef_picClass
    {k : Type} [Field k]
    {B B' : Type} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
    [IsLocalRing B] [Nontrivial B'] [FiniteDimensional k B]
    {π_B : B →ₐ[k] k} {φ : B →ₐ[k] B'} {hφ_surj : Function.Surjective φ}
    {a : B} {hker : RingHom.ker φ.toRingHom = Ideal.span {a}}
    {ha_soc : ∀ m ∈ IsLocalRing.maximalIdeal B, m * a = 0}
    {A_B : Over (Spec (.of B))} [AddObj A_B]
    {y₀ : 𝟙_ (Over (Spec (.of B))) ⟶ A_B}
    {hy₀_k : (Over.homMk (specMap π_B.toRingHom) rfl :
      (Over.map (specMap π_B.toRingHom)).obj (𝟙_ _) ⟶ 𝟙_ _) ≫ y₀ = 0}
    {L : Pic A_B.left}
    (D : PicSqZeroData π_B φ hφ_surj hker ha_soc y₀ hy₀_k L) :
    (picSqZeroMRef D).picClass = D.M.picClass := by
  rw [LineBundle.picClass_eq_iff]
  refine ⟨fun p ↦ PointFn.ofSection (D.inv_u p.1) * D.M.transition (D.cov_i p.1) p.2,
    ⟨⟨fun p ↦ ((((PointFn.isRegularOn_ofSection (D.inv_u p.1)).mono
          (inf_le_left (a := D.V p.1) (b := D.M.opens p.2))).mul
        ((D.M.regular (D.cov_i p.1) p.2).mono
          (le_inf (inf_le_left.trans (D.hV_le p.1))
            (inf_le_right (a := D.V p.1) (b := D.M.opens p.2))))).mono
        (le_inf le_rfl le_rfl)),
      fun p q C t hp hq ↦ ?_⟩, fun p C t hp ↦ ?_⟩⟩
  · obtain ⟨hp1, hp2⟩ := landsIn_inf.1 hp
    obtain ⟨hq1, hq2⟩ := landsIn_inf.1 hq
    change LandsIn t (D.V p.1) at hp1
    change LandsIn t (D.V q.1) at hq1
    simp only [picSqZeroMRef, LineBundle.mul_transition, LineBundle.inv_transition, Pi.mul_apply,
      PointFn.ofSection_eq hp1, PointFn.ofSection_eq hq1]
    have hq_inv : (PointFn.evalSection t hq1).hom (D.u_fun q.1) *
        (PointFn.evalSection t hq1).hom (D.inv_u q.1) = 1 := by
      rw [← map_mul, D.h_mul_inv q.1, map_one]
    have hM_tr := D.M.transition_trans (D.cov_i p.1) (D.cov_i q.1) q.2 C t
      (hp1.mono (D.hV_le p.1)) (hq1.mono (D.hV_le q.1)) hq2
    have hM_inv := D.M.transition_trans (D.cov_i p.1) p.2 q.2 C t
      (hp1.mono (D.hV_le p.1)) hp2 hq2
    have hM_mul := LineBundle.transition_mul_transition D.M hq2 hp2
    calc (PointFn.evalSection t hp1).hom (D.inv_u p.1) * D.M.transition (D.cov_i p.1) p.2 C t
        = (PointFn.evalSection t hp1).hom (D.inv_u p.1) * D.M.transition (D.cov_i p.1) p.2 C t *
            (D.M.transition p.2 q.2 C t * D.M.transition q.2 p.2 C t) *
            ((PointFn.evalSection t hq1).hom (D.u_fun q.1) *
              (PointFn.evalSection t hq1).hom (D.inv_u q.1)) := by
          rw [mul_comm (D.M.transition p.2 q.2 C t) (D.M.transition q.2 p.2 C t),
            hM_mul, hq_inv, mul_one, mul_one]
      _ = (PointFn.evalSection t hp1).hom (D.inv_u p.1) *
            (D.M.transition (D.cov_i p.1) p.2 C t * D.M.transition p.2 q.2 C t) *
            D.M.transition q.2 p.2 C t * (PointFn.evalSection t hq1).hom (D.u_fun q.1) *
            (PointFn.evalSection t hq1).hom (D.inv_u q.1) := by ring
      _ = (PointFn.evalSection t hp1).hom (D.inv_u p.1) * D.M.transition (D.cov_i p.1) q.2 C t *
            D.M.transition q.2 p.2 C t * (PointFn.evalSection t hq1).hom (D.u_fun q.1) *
            (PointFn.evalSection t hq1).hom (D.inv_u q.1) := by rw [hM_inv]
      _ = _ := by rw [← hM_tr]; ring
  · obtain ⟨hp1, hp2⟩ := landsIn_inf.1 hp
    change LandsIn t (D.V p.1) at hp1
    simp only [Pi.mul_apply, PointFn.ofSection_eq hp1]
    exact ((IsUnit.of_mul_eq_one _ (D.h_inv_mul p.1)).map _).mul
      (D.M.isUnit_transition (hp1.mono (D.hV_le p.1)) hp2)

end Lib.HilbertModularForms.Geometry.Engine
