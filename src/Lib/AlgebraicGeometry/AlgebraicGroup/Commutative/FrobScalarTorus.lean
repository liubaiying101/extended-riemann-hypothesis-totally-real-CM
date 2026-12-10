module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
public import TauCeti.AlgebraicGeometry.Frobenius.GroupScheme
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.PointCountUpper
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.CharP
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Points
import TauCeti.AlgebraicGeometry.FiniteEtale.Splitting
import TauCeti.AlgebraicGeometry.Frobenius.FieldPoints
import TauCeti.AlgebraicGeometry.GroupScheme.Etale
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.CategoryTheory.Preadditive.NSMul
import TauCeti.RingTheory.Etale.IndEtale

/-!
# Scalar Power of Frobenius Forces a Commutative Algebraic Group to be a Torus

Proves that if a smooth connected commutative algebraic group `G` over a finite field `k` of
cardinality `Q = p ^ a` satisfies `F_G ^ m = [Q ^ m]` for some `m > 0`, then `G` is a torus:
1. `abelianVariety_dim_eq_zero_of_frob_pow_eq_mulBy`: any abelian variety `B` with `F_B ^ m = [Q ^ m]`
   (and satisfying `MulByDegree`) has dimension `0`.
2. `unipotent_trivial_of_frob_pow_eq_mulBy`: any smooth unipotent affine group scheme `U` of finite
   type with `F_U ^ m = [Q ^ m]` is trivial (`IsIso U.obj.obj.X.hom`).
3. `frob_pow_eq_mulBy_isTorus`: combining the two via `ChevalleyLite` yields `G ≅ T` for a torus
   `T`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj TauCeti TauCeti.AlgebraicGeometry Opposite WithConv
open scoped CategoryTheory.MonObj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative

open Lib.HilbertModularForms.Geometry.Engine

private lemma natCast_pow_eq_of_frob_pow_eq {k : Type} [Field k] {p : ℕ} [Fact p.Prime]
    [CharP k p] {a m : ℕ} (ha : Nat.card k = p ^ a)
    {C : CommGrp (Over (Spec (CommRingCat.of k)))}
    (hFrob : (End.of (Scheme.qPowerFrobeniusCommGrpHom k a ha C) ^ m).asHom =
      (((Nat.card k ^ m : ℕ) : ℤ) : End C).asHom) (t : ℕ) :
    (End.of (Scheme.qPowerFrobeniusCommGrpHom k a ha C) ^ (m * t)).asHom =
      (((Nat.card k ^ (m * t) : ℕ) : ℤ) : End C).asHom := by
  have h1 : End.of (Scheme.qPowerFrobeniusCommGrpHom k a ha C) ^ m =
      ((Nat.card k ^ m : ℕ) : End C) := End.ext (by simpa using hFrob)
  have h2 : End.of (Scheme.qPowerFrobeniusCommGrpHom k a ha C) ^ (m * t) =
      ((Nat.card k ^ (m * t) : ℕ) : End C) := by rw [pow_mul, h1, ← Nat.cast_pow, pow_mul]
  simpa using congrArg End.asHom h2

private lemma frob_pow_eq_mulBy_of_epi {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a m : ℕ} (ha : Nat.card k = p ^ a)
    {C₁ C₂ : CommGrp (Over (Spec (CommRingCat.of k)))} (φ : C₁ ⟶ C₂) [Epi φ.hom.hom.hom]
    (hFrob : (End.of (Scheme.qPowerFrobeniusCommGrpHom k a ha C₁) ^ m).asHom =
      (((Nat.card k ^ m : ℕ) : ℤ) : End C₁).asHom) :
    (End.of (Scheme.qPowerFrobeniusCommGrpHom k a ha C₂) ^ m).asHom =
      (((Nat.card k ^ m : ℕ) : ℤ) : End C₂).asHom := by
  have hnat : ∀ n : ℕ, (End.of (Scheme.qPowerFrobeniusCommGrpHom k a ha C₁) ^ n).asHom ≫ φ =
      φ ≫ (End.of (Scheme.qPowerFrobeniusCommGrpHom k a ha C₂) ^ n).asHom := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ', End.mul_asHom, Category.assoc]
      rw [Scheme.qPowerFrobeniusCommGrpHom_naturality, reassoc_of% ih]
  have hEq : φ ≫ (End.of (Scheme.qPowerFrobeniusCommGrpHom k a ha C₂) ^ m).asHom =
      φ ≫ (((Nat.card k ^ m : ℕ) : ℤ) : End C₂).asHom := by
    rw [← hnat m, hFrob, End.intCast_asHom_comp]
  exact CommGrp.hom_ext _ _ ((cancel_epi φ.hom.hom.hom).mp
    (congrArg (fun f : C₁ ⟶ C₂ ↦ f.hom.hom.hom) hEq))

private lemma isCommMonObj_of_retract {S : Scheme} {X Y : Over S} [GrpObj X] [GrpObj Y]
    [IsCommMonObj X] (p : X ⟶ Y) [IsMonHom p] (s : Y ⟶ X) (hs : s ≫ p = 𝟙 Y) :
    IsCommMonObj Y := by
  rw [isCommMonObj_iff_isMulCommutative]; refine fun Z ↦ ⟨⟨fun f g ↦ ?_⟩⟩
  have h := congrArg (· ≫ p) (mul_comm (f ≫ s) (g ≫ s))
  simpa only [MonObj.mul_comp, Category.assoc, hs, Category.comp_id] using h

private lemma natCard_over_algClosed_eq_finrank {k : Type} [Field k]
    {H : Scheme} (f : H ⟶ Spec (.of k)) [IsFinite f] [Etale f]
    (K : Type) [Field K] [Algebra k K] [IsAlgClosed K] :
    Nat.card (Over.mk (Spec.algebraMap k K) ⟶ Over.mk f) = f.finrank default := by
  let g := Spec.algebraMap k K
  have hfin : (pullback.snd f g).finrank default = f.finrank default := by
    rw [Scheme.Hom.finrank_pullback_snd]; exact congrArg f.finrank (Subsingleton.elim _ _)
  obtain ⟨L, _, _, _, _, _, hcard⟩ :=
    (pullback.snd f g).exists_natCard_hom_eq_finrank_of_isFinite_of_etale default
  have hbij : Function.Bijective (algebraMap K L) := by
    have hinj : Function.Injective (Algebra.linearMap K L) := (algebraMap K L).injective
    let ψ : L →ₐ[K] K := IsAlgClosed.lift
    have hle : Module.finrank K L ≤ 1 := by
      simpa using LinearMap.finrank_le_finrank_of_injective (f := ψ.toLinearMap) ψ.injective
    exact ⟨hinj, LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self,
        le_antisymm hle Module.finrank_pos.ne'.bot_lt]))⟩
  let e : K ≃ₐ[K] L := AlgEquiv.ofBijective (Algebra.ofId K L) hbij
  let eSpec : Over.mk (Spec.algebraMap K K) ≅ Over.mk (Spec.algebraMap K L) :=
    Over.isoMk (Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op) (by
      have hring : CommRingCat.ofHom (algebraMap K L) ≫
          e.symm.toRingEquiv.toCommRingCatIso.hom = CommRingCat.ofHom (algebraMap K K) :=
        CommRingCat.hom_ext (RingHom.ext fun x ↦ e.symm.commutes x)
      erw [← Spec.map_comp, hring]; rfl)
  have hmap : (Over.map g).obj (Over.mk (𝟙 (Spec (.of K)))) = Over.mk (Spec.algebraMap k K) := by
    change Over.mk (𝟙 _ ≫ g) = _; rw [Category.id_comp]
  have hself : Over.mk (𝟙 (Spec (.of K))) = Over.mk (Spec.algebraMap K K) := by
    change Over.mk (𝟙 (Spec (.of K))) = Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K K)))
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have heq : (Over.mk (Spec.algebraMap k K) ⟶ Over.mk f) ≃
      (Over.mk (Spec.algebraMap K L) ⟶ Over.mk (pullback.snd f g)) :=
    (Iso.homCongr (eqToIso hmap).symm (Iso.refl _)).trans <|
      ((Over.mapPullbackAdj g).homEquiv (Over.mk (𝟙 (Spec (.of K)))) (Over.mk f)).trans
        (Iso.homCongr (eqToIso hself ≪≫ eSpec) (Iso.refl _))
  rw [Nat.card_congr heq, hcard, hfin]

/-- If an abelian variety `B` over a finite field `k` of cardinality `Q = p ^ a` satisfies
`F_B ^ m = [Q ^ m]` for some `m > 0`, and satisfies `MulByDegree`, then `B` has dimension `0`. -/
theorem abelianVariety_dim_eq_zero_of_frob_pow_eq_mulBy
    {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} (ha : Nat.card k = p ^ a) {m : ℕ} (hm : 0 < m)
    (B : TauCeti.AlgebraicGeometry.AbelianVariety k)
    (hMul : Lib.HilbertModularForms.Geometry.Engine.MulByDegree k B)
    (hFrob : (End.of (Scheme.qPowerFrobeniusCommGrpHom k a ha (CommGrp.mk B.toOver)) ^ m).asHom =
      (((Nat.card k ^ m : ℕ) : ℤ) : End (CommGrp.mk B.toOver)).asHom) :
    Module.finrank k B.TangentSpace = 0 := by
  let _ : Fintype k := Fintype.ofFinite k
  let K := AlgebraicClosure k
  let T : Over (Spec (.of k)) := Over.mk (Spec.algebraMap k K)
  let g := Module.finrank k B.TangentSpace
  have hQ2 : 2 ≤ Nat.card k := Finite.one_lt_card
  have ha_pos : 0 < a := by
    by_contra! ha0; have : Nat.card k = 1 := by simpa [Nat.eq_zero_of_le_zero ha0] using ha
    omega
  have hcount : ∀ t : ℕ, 0 < t →
      B.toOver.hom.pointCount (m * t) = (Nat.card k ^ (m * t) - 1) ^ (2 * g) := by
    intro t ht
    let r := m * t; have hr : r ≠ 0 := Nat.mul_ne_zero hm.ne' ht.ne'
    have hQr2 : 2 ≤ Nat.card k ^ r := le_trans hQ2 (Nat.le_self_pow hr (Nat.card k))
    let N := Nat.card k ^ r - 1
    have hN_cast : (N : k) ≠ 0 := by
      have hQ0 : (Nat.card k : k) = 0 := by
        rw [ha, Nat.cast_pow, CharP.cast_eq_zero k p, zero_pow ha_pos.ne']
      rw [Nat.cast_sub (by omega), Nat.cast_pow, hQ0, zero_pow hr, zero_sub]; simp
    obtain ⟨hfin, het, hdeg⟩ := hMul N hN_cast
    let fB : Grp.mk B.toOver ⟶ Grp.mk B.toOver := (B.mulBy (N : ℤ)).hom.hom
    let fK : Grp.mk B.toOver ⟶ Grp.mk B.toOver :=
      (CommGrp.forget₂Grp (Over (Spec (.of k)))).map ((N : ℤ) : End (CommGrp.mk B.toOver)).asHom
    have hff : fB = fK := Grp.hom_ext _ _ <| by
      have hpow_nat : ∀ n : ℕ, ∀ u : B ⟶ B,
          AbelianVariety.Hom.toOverHom (u ^ n) = AbelianVariety.Hom.toOverHom u ^ n := by
        intro n u; induction n with
        | zero => simp
        | succ n ih => rw [_root_.pow_succ, AbelianVariety.Hom.toOverHom_mul, ih, _root_.pow_succ]
      change AbelianVariety.Hom.toOverHom (B.mulBy (N : ℤ)) = _
      rw [AbelianVariety.mulBy_eq_zpow, zpow_natCast, hpow_nat, AbelianVariety.Hom.toOverHom_id,
        CommGrp.forget₂Grp_map_hom, CommGrp.intCast_hom_hom_hom, zpow_natCast]
    have : IsFinite fK.hom.hom.left := hff ▸ hfin
    have : Etale fK.hom.hom.left := hff ▸ het
    have : Flat fK.hom.hom.left := inferInstance
    have : IsFinite (GroupScheme.torsion (CommGrp.mk B.toOver) N).X.hom := by
      rw [GroupScheme.torsion_eq_kernel]; exact GroupScheme.isFinite_kernel_hom fK
    have : Etale (GroupScheme.torsion (CommGrp.mk B.toOver) N).X.hom := by
      rw [GroupScheme.torsion_eq_kernel]; exact Grp.etale_kernel_hom fK inferInstance
    have hfinrank : (GroupScheme.torsion (CommGrp.mk B.toOver) N).X.hom.finrank default =
        N ^ (2 * g) := by
      rw [GroupScheme.torsion_eq_kernel]
      exact (GroupScheme.degree_apply fK default).symm.trans (hff ▸ hdeg default)
    rw [B.toOver.hom.pointCount_eq_natCard_fixedPoints_frobeniusAlgEquivOfAlgebraic_pow K hr]
    let S := {x : Spec (.of K) ⟶ B.toScheme //
      x ≫ B.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap k K)) ∧
        Spec.map (CommRingCat.ofHom
          ((FiniteField.frobeniusAlgEquivOfAlgebraic k K ^ r : K ≃ₐ[k] K) : K →+* K)) ≫ x = x}
    have e1 : S ≃ (zpowGroupHom (N : ℤ) : (T ⟶ B.toOver) →* (T ⟶ B.toOver)).ker :=
      { toFun := fun x ↦ ⟨Over.homMk x.1 x.2.1, by
          rw [MonoidHom.mem_ker, zpowGroupHom_apply, zpow_natCast]
          have hfx : (End.of (Scheme.qPowerFrobeniusOver k a ha T) ^ r).asHom ≫
              (Over.homMk x.1 x.2.1 : T ⟶ B.toOver) = Over.homMk x.1 x.2.1 := by
            apply Over.OverMorphism.ext
            change (End.of (Scheme.qPowerFrobeniusOver k a ha T) ^ r).asHom.left ≫ x.1 = x.1
            rw [Scheme.qPowerFrobeniusOver_pow_left_eq_SpecMap]; exact x.2.2
          have hpow : (Over.homMk x.1 x.2.1 : T ⟶ B.toOver) ^ (Nat.card k ^ r) =
              Over.homMk x.1 x.2.1 := by
            rw [← zpow_natCast, ← Category.comp_id (Over.homMk x.1 x.2.1 : T ⟶ B.toOver),
              ← GrpObj.comp_zpow, ← CommGrp.intCast_hom_hom_hom (CommGrp.mk B.toOver),
              ← natCast_pow_eq_of_frob_pow_eq ha hFrob t,
              Scheme.qPowerFrobeniusCommGrpHom_pow_hom_hom_hom,
              Scheme.comp_qPowerFrobeniusOver_pow]; exact hfx
          rw [← mul_left_cancel_iff (a := (Over.homMk x.1 x.2.1 : T ⟶ B.toOver)),
            ← _root_.pow_succ', Nat.sub_add_cancel (by omega), hpow, _root_.mul_one]⟩
        invFun := fun y ↦ ⟨y.1.left, Over.w y.1, by
          have hyN : y.1 ^ N = 1 := by
            have h := y.2; rw [MonoidHom.mem_ker, zpowGroupHom_apply, zpow_natCast] at h; exact h
          have hy : y.1 ^ (Nat.card k ^ r) = y.1 := by
            rw [← Nat.sub_add_cancel (show 1 ≤ Nat.card k ^ r by omega), _root_.pow_succ, hyN,
              _root_.one_mul]
          have hfx : (End.of (Scheme.qPowerFrobeniusOver k a ha T) ^ r).asHom ≫ y.1 = y.1 := by
            rw [← Scheme.comp_qPowerFrobeniusOver_pow k a ha y.1 r,
              ← Scheme.qPowerFrobeniusCommGrpHom_pow_hom_hom_hom k a ha (CommGrp.mk B.toOver),
              natCast_pow_eq_of_frob_pow_eq ha hFrob t, CommGrp.intCast_hom_hom_hom,
              GrpObj.comp_zpow, Category.comp_id, zpow_natCast]; exact hy
          rw [← Scheme.qPowerFrobeniusOver_pow_left_eq_SpecMap k a ha K r]
          exact congrArg Over.Hom.left hfx⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have e2 : (zpowGroupHom (N : ℤ) : (T ⟶ B.toOver) →* (T ⟶ B.toOver)).ker ≃
        (Over.mk (Spec.algebraMap k K) ⟶
          Over.mk (GroupScheme.torsion (CommGrp.mk B.toOver) N).X.hom) :=
      (GroupScheme.torsionPointsMulEquiv (CommGrp.mk B.toOver) N T).symm.toEquiv
    rw [Nat.card_congr (e1.trans e2), natCard_over_algClosed_eq_finrank _ K, hfinrank]
  obtain ⟨C, hC⟩ := exists_pointCount_le_of_abelianVariety B
  by_contra hg0
  have hg_pos : 0 < g := Nat.pos_of_ne_zero hg0
  let t := C + 2; let N := Nat.card k ^ (m * t)
  have hN_ge : C + 2 ≤ N := by
    have h2pow : C + 2 < 2 ^ (C + 2) := Nat.lt_two_pow_self
    have hle1 : 2 ^ (C + 2) ≤ 2 ^ (m * t) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left t hm)
    have hle2 := Nat.pow_le_pow_left hQ2 (m * t); omega
  have hsq : C * N < (N - 1) ^ 2 := by zify [show 2 ≤ N by omega, show 1 ≤ N by omega]; nlinarith
  have hpow_lt : C * N ^ g < (N - 1) ^ (2 * g) := by
    have h1 : C * N ^ g ≤ (C * N) ^ g := by
      rcases Nat.eq_zero_or_pos C with rfl | hCpos
      · simp [hg_pos.ne']
      · rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow hg_pos.ne' C)
    simpa [pow_mul] using lt_of_le_of_lt h1 (Nat.pow_lt_pow_left hsq hg_pos.ne')
  have hle := hC (m * t) (Nat.mul_pos hm (by omega))
  rw [hcount t (by omega)] at hle
  change (N - 1) ^ (2 * g) ≤ C * Nat.card k ^ (m * t * g) at hle
  rw [pow_mul (Nat.card k) (m * t) g] at hle
  exact not_le_of_gt hpow_lt hle

/-- If a smooth unipotent affine group scheme `U` of finite type over a finite field `k` of
cardinality `Q = p ^ a` satisfies `F_U ^ m = [Q ^ m]` for some `m > 0`, then `U` is trivial
(`IsIso U.obj.obj.X.hom`). -/
theorem unipotent_trivial_of_frob_pow_eq_mulBy
    {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} (ha : Nat.card k = p ^ a) {m : ℕ} (hm : 0 < m)
    (U : TauCeti.FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))
    (hU : TauCeti.smoothUnipotentAffineGroupSchemeProperty k U)
    [IsCommMonObj U.obj.obj.X]
    (hFrob : (End.of (Scheme.qPowerFrobeniusCommGrpHom k a ha (CommGrp.mk U.obj.obj.X)) ^ m).asHom =
      (((Nat.card k ^ m : ℕ) : ℤ) : End (CommGrp.mk U.obj.obj.X)).asHom) :
    IsIso U.obj.obj.X.hom := by
  let _ : Fintype k := Fintype.ofFinite k
  let K := AlgebraicClosure k
  have ha_pos : 0 < a := by
    by_contra! ha0; have : Nat.card k = 1 := by simpa [Nat.eq_zero_of_le_zero ha0] using ha
    have := Finite.one_lt_card (α := k); omega
  let H₀ := ((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of k)).inverse.obj U.obj).unop
  let eSpec := AffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraIso k U.obj
  have : LocallyOfFiniteType U.obj.obj.X.hom :=
    (finiteTypeAffineGroupSchemeProperty_iff (CommRingCat.of k) U.obj).mp U.property
  have : IsIso eSpec.hom.hom.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map ((Grp.forget _).map eSpec.hom)))
  have : Smooth U.obj.obj.X.hom := smooth_of_smoothUnipotentAffineGroupSchemeProperty k U hU
  have : LocallyOfFiniteType ((hopfSpec (CommRingCat.of k)).obj (op H₀)).X.hom := by
    rw [← Over.w eSpec.hom.hom.hom]; infer_instance
  have : Smooth ((hopfSpec (CommRingCat.of k)).obj (op H₀)).X.hom := by
    rw [← Over.w eSpec.hom.hom.hom]; infer_instance
  have : Algebra.FiniteType k H₀ := (algebraFiniteType_iff_locallyOfFiniteType_hopfSpec k H₀).mpr inferInstance
  have : Algebra.Smooth k H₀ := (smoothCommHopfAlgProperty_iff H₀).mp
    ((algebraSmooth_iff_smooth_hopfSpec k H₀).mpr (by rw [smoothAffineGroupSchemeProperty_iff]; infer_instance))
  have : IsReduced H₀ := isReduced_of_smooth k H₀
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hunipH₀ : ∀ g : WithConv (H₀ →ₐ[k] K), HopfAlgebra.IsUnipotentPoint g := by
    let E := finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat k
    let H := (E.inverse.obj U).unop
    let e₁ := (commHopfAlgCatOpEquivAffineGroupSchemeCat.functorObjIso k (op H.obj)) ≪≫
      (finiteTypeAffineGroupSchemeProperty (CommRingCat.of k)).ι.mapIso
        ((finiteTypeCommHopfAlgCatOpEquivFiniteTypeAffineGroupSchemeCat.functorObjIso k
          (op H)).symm ≪≫ E.counitIso.app U)
    let eH : H.obj ≅ H₀ := ((commHopfAlgCatOpEquivAffineGroupSchemeCat
      (CommRingCat.of k)).functor.preimageIso (e₁ ≪≫
        ((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of k)).counitIso.app
          U.obj).symm)).unop.symm
    exact (geometricallyUnipotentPointsCommHopfAlgProperty_iff k H₀).mp
      ((geometricallyUnipotentPointsCommHopfAlgProperty k).prop_of_iso eH
        ((geometricallyUnipotentPointsCommHopfAlgProperty_iff k H.obj).mpr
          ((smoothUnipotentAffineGroupSchemeProperty_iff k U).mp hU).2))
  have hall_one : ∀ g : WithConv (H₀ →ₐ[k] K), g = 1 := fun g ↦ by
    let T₀ := (Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of k))
    let T := Over.mk (Spec.algebraMap k K)
    let eT : T ≅ T₀ := (algSpecObjIsoOverMk (R := CommRingCat.of k) (CommAlgCat.of k K)).symm
    let φpt := (AffineGroupSchemeCat.algebraPointsFunctorIsoCoordinatePointsFunctor k U.obj).inv.app
      (CommAlgCat.of k K)
    let x : T ⟶ U.obj.obj.X := eT.hom ≫ φpt.hom g
    obtain ⟨e, he⟩ := HopfAlgebra.IsUnipotentPoint.exists_pow_char_pow_eq_one p (hunipH₀ g)
    have hgpow : g ^ (Nat.card k ^ (m * e)) = 1 := by
      have hdvd : p ^ e ∣ Nat.card k ^ (m * e) := by
        rw [ha, ← pow_mul]
        exact Nat.pow_dvd_pow p (by nlinarith [Nat.mul_pos ha_pos hm])
      obtain ⟨q, hq⟩ := hdvd; rw [hq, pow_mul, he, one_pow]
    have hxpow : x ^ (Nat.card k ^ (m * e)) = 1 := by
      let g₀ : (HopfAlgebra.pointsFunctor (R := k) (H := H₀)).obj (CommAlgCat.of k K) := g
      have hm1 : (φpt.hom g₀ : T₀ ⟶ U.obj.obj.X) ^ (Nat.card k ^ (m * e)) = 1 :=
        (map_pow φpt.hom g₀ (Nat.card k ^ (m * e))).symm.trans
          (by rw [show g₀ ^ (Nat.card k ^ (m * e)) = 1 from hgpow]; exact φpt.hom.map_one)
      exact (MonObj.comp_pow _ _ _).symm.trans
        ((congrArg (eT.hom ≫ ·) hm1).trans (MonObj.comp_one _))
    have hfx : (End.of (Scheme.qPowerFrobeniusOver k a ha T) ^ (m * e)).asHom ≫ x = 1 := by
      rw [← Scheme.comp_qPowerFrobeniusOver_pow k a ha x (m * e),
        ← Scheme.qPowerFrobeniusCommGrpHom_pow_hom_hom_hom k a ha (CommGrp.mk U.obj.obj.X),
        natCast_pow_eq_of_frob_pow_eq ha hFrob e, CommGrp.intCast_hom_hom_hom,
        GrpObj.comp_zpow, Category.comp_id, zpow_natCast]; exact hxpow
    let σ := (End.of (Scheme.qPowerFrobeniusOver k a ha T) ^ (m * e)).asHom
    have hσIsoLeft : IsIso σ.left := by
      rw [Scheme.qPowerFrobeniusOver_pow_left_eq_SpecMap]
      let φ : K ≃+* K := (FiniteField.frobeniusAlgEquivOfAlgebraic k K ^ (m * e)).toRingEquiv
      have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
      change IsIso (Spec.map (CommRingCat.ofHom φ.toRingHom)); infer_instance
    have : IsIso σ :=
      (isIso_iff_of_reflects_iso σ (Over.forget (Spec (CommRingCat.of k)))).mp hσIsoLeft
    have hpt1 : φpt.hom g = (1 : T₀ ⟶ U.obj.obj.X) := (cancel_epi eT.hom).mp
      (((cancel_epi σ).mp (hfx.trans (MonObj.comp_one σ).symm)).trans (MonObj.comp_one eT.hom).symm)
    exact (ConcreteCategory.bijective_of_isIso φpt).1 (hpt1.trans φpt.hom.map_one.symm)
  have hsurj : Function.Surjective (algebraMap k H₀) := fun h ↦
    ⟨Bialgebra.counitAlgHom k H₀ h, eq_of_forall_algHom_apply_eq (k := k) (K := K) fun f ↦ by
      have hfh := congrArg (fun u : WithConv (H₀ →ₐ[k] K) ↦ u.ofConv h) (hall_one (WithConv.toConv f))
      rw [WithConv.ofConv_toConv, AlgHom.convOne_apply] at hfh; simpa [AlgHom.commutes] using hfh.symm⟩
  have : Nontrivial H₀ := (Bialgebra.counitAlgHom k H₀).domain_nontrivial
  have : IsIso (CommRingCat.ofHom (algebraMap k H₀)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨(algebraMap k H₀).injective, hsurj⟩
  have hIsoHopf : IsIso ((hopfSpec (CommRingCat.of k)).obj (op H₀)).X.hom := by
    rw [hopfSpec_obj_X_hom]
    have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k H₀))) := inferInstance; infer_instance
  rw [← Over.w eSpec.hom.hom.hom] at hIsoHopf
  exact IsIso.of_isIso_comp_left eSpec.hom.hom.hom.left U.obj.obj.X.hom

private lemma isIso_kernel_ι_of_isIso_target {S : Scheme} {G H : Grp (Over S)}
    (q : G ⟶ H) (hH : IsIso H.X.hom) : IsIso (kernel.ι q) := by
  have huniq : ∀ x y : G.X ⟶ H.X, x = y := fun x y ↦ by
    apply Over.OverMorphism.ext; rw [← cancel_mono H.X.hom, Over.w x, Over.w y]
  have htriv : 𝟙 G ≫ q = 0 := by rw [Grp.hom_ext q 0 (huniq _ _), Category.id_comp]
  refine ⟨kernel.lift q (𝟙 G) htriv, ?_, kernel.lift_ι q (𝟙 G) htriv⟩
  apply (cancel_mono (kernel.ι q)).mp
  rw [Category.assoc, kernel.lift_ι, Category.id_comp, Category.comp_id]

/-- **Main theorem.** If a smooth connected commutative algebraic group `G` over a finite field `k`
of cardinality `Q = p ^ a` satisfies `F_G ^ m = [Q ^ m]` for some `m > 0`, and satisfies
`ChevalleyLite` and `MulByDegree`, then `G` is isomorphic to a torus over `k`. -/
theorem frob_pow_eq_mulBy_isTorus
    {k : Type} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} (ha : Nat.card k = p ^ a) {m : ℕ} (hm : 0 < m)
    (G : Over (Spec (CommRingCat.of k)))
    [GrpObj G] [IsCommMonObj G] [Smooth G.hom] [GeometricallyConnected G.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    (hChev : Lib.HilbertModularForms.Geometry.Engine.ChevalleyLite k G)
    (hMul : ∀ B : TauCeti.AlgebraicGeometry.AbelianVariety k,
      Lib.HilbertModularForms.Geometry.Engine.MulByDegree k B)
    (hFrob : (End.of (Scheme.qPowerFrobeniusCommGrpHom k a ha (CommGrp.mk G)) ^ m).asHom =
      (((Nat.card k ^ m : ℕ) : ℤ) : End (CommGrp.mk G)).asHom) :
    ∃ T : TauCeti.FiniteTypeAffineGroupSchemeCat (CommRingCat.of k),
      TauCeti.torusAffineGroupSchemeProperty k T ∧ Nonempty (Grp.mk G ≅ T.obj.obj) := by
  obtain ⟨B, q, T, U, hflat, hsurj, hT, hU, ⟨e⟩⟩ := hChev
  have : Epi q.hom.hom.left := Flat.epi_of_flat_of_surjective _
  have : Epi q.hom.hom := Over.epi_of_epi_left _
  let qC : CommGrp.mk G ⟶ CommGrp.mk B.toOver := CommGrp.homMk q.hom.hom
  have : Epi qC.hom.hom.hom := by rw [CommGrp.homMk_hom_hom_hom]; infer_instance
  have hdimB : Module.finrank k B.TangentSpace = 0 :=
    abelianVariety_dim_eq_zero_of_frob_pow_eq_mulBy ha hm B (hMul B)
      (frob_pow_eq_mulBy_of_epi ha qC hFrob)
  have hB0 : B.dim = 0 := (B.finrank_tangentSpace_eq_dim.symm).trans (by simp [hdimB])
  have : IsIso (kernel.ι q) :=
    isIso_kernel_ι_of_isIso_target q ((AbelianVariety.isIso_toOver_hom_iff B).mpr hB0)
  let isoTU : Grp.mk G ≅ Grp.mk (T.obj.obj.X ⊗ U.obj.obj.X) := (asIso (kernel.ι q)).symm ≪≫ e
  have hcommTU := isCommMonObj_of_retract isoTU.hom.hom.hom isoTU.inv.hom.hom
    (by rw [← Grp.comp_hom_hom, isoTU.inv_hom_id, Grp.id_hom_hom])
  let secU : U.obj.obj.X ⟶ T.obj.obj.X ⊗ U.obj.obj.X := lift 1 (𝟙 U.obj.obj.X)
  have hsecU : secU ≫ snd T.obj.obj.X U.obj.obj.X = 𝟙 U.obj.obj.X := lift_snd _ _
  have hcommU := isCommMonObj_of_retract (snd T.obj.obj.X U.obj.obj.X) secU hsecU
  let prU : CommGrp.mk G ⟶ CommGrp.mk U.obj.obj.X :=
    CommGrp.homMk (isoTU.hom.hom.hom ≫ snd T.obj.obj.X U.obj.obj.X)
  have : IsSplitEpi (snd T.obj.obj.X U.obj.obj.X) := ⟨⟨secU, hsecU⟩⟩
  have : Epi prU.hom.hom.hom := by rw [CommGrp.homMk_hom_hom_hom]; infer_instance
  have hUiso : IsIso U.obj.obj.X.hom :=
    unipotent_trivial_of_frob_pow_eq_mulBy ha hm U hU (frob_pow_eq_mulBy_of_epi ha prU hFrob)
  let fstT : Grp.mk (T.obj.obj.X ⊗ U.obj.obj.X) ⟶ T.obj.obj := Grp.homMk (fst _ _)
  have hfstIsoOver : IsIso fstT.hom.hom := by
    refine ⟨lift (𝟙 T.obj.obj.X) 1, ?_, lift_fst _ _⟩
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [fstT]) ?_
    apply Over.OverMorphism.ext; rw [← cancel_mono U.obj.obj.X.hom, Over.w, Over.w]
  have : IsIso fstT :=
    (isIso_iff_of_reflects_iso fstT (Grp.forget₂Mon (Over (Spec (.of k))))).mp
      ((isIso_iff_of_reflects_iso fstT.hom (Mon.forget (Over (Spec (.of k))))).mp hfstIsoOver)
  exact ⟨T, hT, ⟨isoTU ≪≫ asIso fstT⟩⟩

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative
