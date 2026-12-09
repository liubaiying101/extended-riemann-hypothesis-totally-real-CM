module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaStruct
import Lib.HilbertModularForms.Geometry.Engine.RMSqZeroTwoNsmul
import Lib.HilbertModularForms.Geometry.Engine.RMTwoTorsionStep
import Mathlib.Tactic.Lemma

/-!
# Two-Torsion Pairing Surjectivity over Finite Local Algebras

Proves `exists_twoTorsion_pairing_eq_of_finiteLocal` via strong induction and `RMTwoTorsionStep`.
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

lemma exists_twoTorsion_pairing_eq_of_finiteLocal [IsNoetherianRing O]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (hpic : RMPicSqZeroBound Xsh)
    {k : Type} [Field k] [IsAlgClosed k] [CharP k 2]
    {x1 : Spec (.of k) ⟶ Xsh.U_sh.toScheme} (hx : xshHasSpanningCoords Xsh x1) :
    ∀ (d : ℕ) {B : Type} [CommRing B] [IsLocalRing B] [Algebra k B] [FiniteDimensional k B],
      Module.finrank k B ≤ d →
      ∀ (π_B : B →ₐ[k] k),
        let q_B := specMap π_B.toRingHom
        let z0 := specMap (algebraMap k B) ≫ x1
        have hq : q_B ≫ z0 = x1 := by
          dsimp [q_B, z0]; rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
          have h_id : CommRingCat.ofHom (π_B.toRingHom.comp (algebraMap k B)) = 𝟙 _ :=
            CommRingCat.hom_ext (RingHom.ext fun c ↦ by simp)
          exact (congrArg (fun f ↦ Spec.map f ≫ x1) h_id).trans (by rw [Spec.map_id, Category.id_comp])
        let A_B := xshFiber Xsh z0
        let c₀ := (xshFiberBundle Xsh z0).picClass
        ∀ L₀ : Pic A_B.left,
          2 • L₀ = 0 →
          L₀.pull (xshFiberMap Xsh hq).left = 0 →
          ∃ y : 𝟙_ (Over (Spec (.of B))) ⟶ A_B,
            (2 : ℕ) • y = 0 ∧
            (Over.homMk q_B rfl :
              (Over.map q_B).obj (𝟙_ (Over (Spec (.of k)))) ⟶ 𝟙_ (Over (Spec (.of B)))) ≫ y = 0 ∧
            c₀.pairing (SemiCartesianMonoidalCategory.toUnit A_B ≫ y) (𝟙 A_B) = L₀ := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro B _ _ _ _ hd π_B q_B z0 hq A_B c₀ L₀ h2L₀ hL₀_k
    have hker_π : RingHom.ker π_B.toRingHom = IsLocalRing.maximalIdeal B :=
      IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective π_B.toRingHom
        fun x ↦ ⟨algebraMap k B x, by simp⟩)
    by_cases hd1 : Module.finrank k B ≤ 1
    · have hker_bot : LinearMap.ker π_B.toLinearMap = ⊥ := by
        have hdim := LinearMap.finrank_range_add_finrank_ker π_B.toLinearMap
        have hrange : LinearMap.range π_B.toLinearMap = ⊤ :=
          LinearMap.range_eq_top.mpr fun x ↦ ⟨algebraMap k B x, by simp⟩
        rw [hrange, finrank_top, Module.finrank_self] at hdim
        exact Submodule.finrank_eq_zero.mp (by omega)
      have hinj_π : Function.Injective π_B := LinearMap.ker_eq_bot.mp hker_bot
      have hsurj_π : Function.Surjective π_B := fun x ↦ ⟨algebraMap k B x, by simp⟩
      let eB : B ≃ₐ[k] k := AlgEquiv.ofBijective π_B ⟨hinj_π, hsurj_π⟩
      have h_iso_k : IsIso q_B :=
        ⟨specMap eB.symm.toRingHom,
          by dsimp [q_B, specMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
             have h_id : CommRingCat.ofHom (π_B.toRingHom.comp eB.symm.toRingHom) = 𝟙 _ :=
               CommRingCat.hom_ext (RingHom.ext fun c ↦ eB.apply_symm_apply c)
             exact (congrArg Spec.map h_id).trans (Spec.map_id _),
          by dsimp [q_B, specMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
             have h_id : CommRingCat.ofHom (eB.symm.toRingHom.comp π_B.toRingHom) = 𝟙 _ :=
               CommRingCat.hom_ext (RingHom.ext fun b ↦ eB.symm_apply_apply b)
             exact (congrArg Spec.map h_id).trans (Spec.map_id _)⟩
      have h_iso_fib : IsIso (xshFiberMap Xsh hq).left := by
        have hpb := (xshFiberMap_isGroupBaseChange Xsh hq).isPullback
        exact MorphismProperty.of_isPullback hpb.flip h_iso_k
      have hL₀_zero : L₀ = 0 := by
        have h1 := congrArg (Pic.pull (inv (xshFiberMap Xsh hq).left)) hL₀_k
        rwa [← Pic.pull_comp, IsIso.inv_hom_id, Pic.pull_id, map_zero] at h1
      refine ⟨0, by simp, by simp, ?_⟩
      simp [Pic.pairing, Pic.atPoint, hL₀_zero]
    · have h_dim_pos : 0 < Module.finrank k (LinearMap.ker π_B.toLinearMap) := by
        have hdim := LinearMap.finrank_range_add_finrank_ker π_B.toLinearMap
        have hrange : LinearMap.range π_B.toLinearMap = ⊤ :=
          LinearMap.range_eq_top.mpr fun x ↦ ⟨algebraMap k B x, by simp⟩
        rw [hrange, finrank_top, Module.finrank_self] at hdim
        omega
      have hmax_ne_bot : IsLocalRing.maximalIdeal B ≠ ⊥ := by
        intro hbot
        have : LinearMap.ker π_B.toLinearMap = ⊥ := by
          ext x; change π_B x = 0 ↔ x = 0; rw [← RingHom.mem_ker]
          exact (hker_π ▸ hbot ▸ Ideal.mem_bot : x ∈ RingHom.ker π_B.toRingHom ↔ x = 0)
        rw [this, finrank_bot] at h_dim_pos; omega
      have hmax_nilp : ∃ N : ℕ, IsLocalRing.maximalIdeal B ^ N = ⊥ :=
        finiteLocal_maximalIdeal_pow_eq_bot π_B
      classical
      let M := Nat.find hmax_nilp
      have hM_spec : IsLocalRing.maximalIdeal B ^ M = ⊥ := Nat.find_spec hmax_nilp
      have hM_ge2 : 2 ≤ M := by
        by_contra hlt; interval_cases M
        · have : (1 : B) ∈ (⊥ : Ideal B) := hM_spec ▸ (by simp)
          exact one_ne_zero (Ideal.mem_bot.mp this)
        · exact hmax_ne_bot (pow_one (IsLocalRing.maximalIdeal B) ▸ hM_spec)
      let s := M - 1
      have hs_ne : IsLocalRing.maximalIdeal B ^ s ≠ ⊥ := Nat.find_min hmax_nilp (by omega)
      have hs1 : IsLocalRing.maximalIdeal B ^ (s + 1) = ⊥ := by
        rw [show s + 1 = M by omega]; exact hM_spec
      obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs_ne
      have ha_max : a ∈ IsLocalRing.maximalIdeal B :=
        Ideal.pow_le_self (by omega : s ≠ 0) ha_mem
      have ha_soc : ∀ m ∈ IsLocalRing.maximalIdeal B, m * a = 0 := fun m hm ↦ by
        rw [← Ideal.mem_bot, ← hs1, pow_succ']; exact Ideal.mul_mem_mul hm ha_mem
      let I : Ideal B := Ideal.span {a}
      let B' := B ⧸ I
      let φ : B →ₐ[k] B' := Ideal.Quotient.mkₐ k I
      have hφ_surj : Function.Surjective φ := Ideal.Quotient.mk_surjective
      have hI_le_max : I ≤ IsLocalRing.maximalIdeal B :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha_max)
      have hI_ne_top : I ≠ ⊤ :=
        ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal B).ne_top hI_le_max
      have : Nontrivial B' := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
      have : IsLocalRing B' := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
        rcases IsLocalRing.isUnit_or_isUnit_one_sub_self b with hu | hu
        · exact Or.inl (hu.map φ.toRingHom)
        · exact Or.inr (hu.map (Ideal.Quotient.mk I))
      have : FiniteDimensional k B' := Module.Finite.of_surjective φ.toLinearMap hφ_surj
      have hker_φ : RingHom.ker φ.toRingHom = I := by
        ext x; change Ideal.Quotient.mk I x = 0 ↔ x ∈ I; exact Ideal.Quotient.eq_zero_iff_mem
      have hker_sq : ∀ x y : B, φ x = 0 → φ y = 0 → x * y = 0 := fun x y hx hy ↦ by
        have hx' : x ∈ I := (Ideal.Quotient.eq_zero_iff_mem).mp hx
        have hy' : y ∈ I := (Ideal.Quotient.eq_zero_iff_mem).mp hy
        rw [Ideal.mem_span_singleton] at hx' hy'
        obtain ⟨c₁, rfl⟩ := hx'; obtain ⟨c₂, rfl⟩ := hy'
        calc (a * c₁) * (a * c₂) = c₁ * c₂ * (a * a) := by ring
          _ = 0 := by rw [ha_soc a ha_max, mul_zero]
      have hker_lin : LinearMap.ker φ.toLinearMap = Submodule.span k {a} := by
        ext x; rw [LinearMap.mem_ker]
        change Ideal.Quotient.mk I x = 0 ↔ x ∈ Submodule.span k {a}
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Submodule.mem_span_singleton]
        constructor
        · rintro ⟨c, rfl⟩; refine ⟨π_B c, ?_⟩
          have hc_max : c - algebraMap k B (π_B c) ∈ IsLocalRing.maximalIdeal B := by
            rw [← hker_π, RingHom.mem_ker, map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              AlgHom.commutes]; simp
          have h0 := ha_soc _ hc_max; rw [sub_mul] at h0
          rw [mul_comm a c, sub_eq_zero.mp h0, Algebra.smul_def]
        · rintro ⟨c, rfl⟩; exact ⟨algebraMap k B c, by rw [Algebra.smul_def, mul_comm]⟩
      have hker_dim : Module.finrank k (RingHom.ker φ.toRingHom) = 1 := by
        change Module.finrank k (LinearMap.ker φ.toLinearMap) = 1
        rw [hker_lin, finrank_span_singleton ha_ne]
      have hB'_dim : Module.finrank k B' < d := by
        have hdim := LinearMap.finrank_range_add_finrank_ker φ.toLinearMap
        have hrange : LinearMap.range φ.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hφ_surj
        rw [hrange, finrank_top] at hdim
        have hker1 : Module.finrank k (LinearMap.ker φ.toLinearMap) = 1 := by
          rw [hker_lin, finrank_span_singleton ha_ne]
        omega
      let π_B' : B' →ₐ[k] k :=
        Ideal.Quotient.liftₐ I π_B fun x hx ↦ by
          change π_B x = 0
          rw [← RingHom.mem_ker]; exact (hker_π ▸ hI_le_max hx : x ∈ RingHom.ker π_B.toRingHom)
      have hφ_alg : (φ.toRingHom.comp (algebraMap k B)) = algebraMap k B' := by ext c; simp
      let q_B' := specMap π_B'.toRingHom
      let z0' := specMap (algebraMap k B') ≫ x1
      have hq' : q_B' ≫ z0' = x1 := by
        dsimp [q_B', z0']; rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have h_id : CommRingCat.ofHom (π_B'.toRingHom.comp (algebraMap k B')) = 𝟙 _ :=
          CommRingCat.hom_ext (RingHom.ext fun c ↦ by simp)
        exact (congrArg (fun f ↦ Spec.map f ≫ x1) h_id).trans (by rw [Spec.map_id, Category.id_comp])
      have h_pb_fac : specMap φ.toRingHom ≫ z0 = z0' := by
        dsimp [z0, z0']; rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        exact congrArg (fun f ↦ Spec.map f ≫ x1) (CommRingCat.hom_ext hφ_alg)
      have hq_fac : q_B' ≫ specMap φ.toRingHom = q_B := by
        dsimp [q_B', q_B, specMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        exact Spec.map_inj.mpr (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
      let ιφ_pb : ((Over.pullback (specMap φ.toRingHom)).obj A_B).left ⟶ A_B.left :=
        pullback.fst A_B.hom (specMap φ.toRingHom)
      let A_B'_base := xshFiber Xsh z0'
      let ιφ_fib : A_B'_base.left ⟶ A_B.left := (xshFiberMap Xsh h_pb_fac).left
      let e_pb_hom : ((Over.pullback (specMap φ.toRingHom)).obj A_B) ⟶ A_B'_base :=
        Over.homMk (pullback.lift (pullback.fst _ _ ≫ (xshToFamily Xsh z0).left)
          (pullback.snd _ _) (by
            have hw1 : (xshToFamily Xsh z0).left ≫ Xsh.A_U.hom = A_B.hom ≫ z0 := by
              dsimp [xshToFamily, A_B, xshFiber]; exact pullback.condition
            rw [Category.assoc, hw1, ← Category.assoc, pullback.condition, Category.assoc, h_pb_fac]))
          (by exact pullback.lift_snd _ _ _)
      let e_pb_inv : A_B'_base ⟶ ((Over.pullback (specMap φ.toRingHom)).obj A_B) :=
        Over.homMk (pullback.lift ιφ_fib A_B'_base.hom (Over.w (xshFiberMap Xsh h_pb_fac)))
          (by exact pullback.lift_snd _ _ _)
      let e_pb : ((Over.pullback (specMap φ.toRingHom)).obj A_B) ≅ A_B'_base :=
        { hom := e_pb_hom, inv := e_pb_inv
          hom_inv_id := Over.OverMorphism.ext (pullback.hom_ext
            (by rw [Over.comp_left, Category.assoc]; dsimp only [e_pb_inv]; erw [pullback.lift_fst]
                rw [Over.id_left, Category.id_comp]; apply pullback.hom_ext
                · rw [Category.assoc, show ιφ_fib = (xshFiberMap Xsh h_pb_fac).left from rfl,
                    show pullback.fst Xsh.A_U.hom z0 = (xshToFamily Xsh z0).left from rfl,
                    xshFiberMap_comp_toFamily]
                  dsimp only [e_pb_hom]; erw [pullback.lift_fst]
                · rw [Category.assoc, show ιφ_fib = (xshFiberMap Xsh h_pb_fac).left from rfl,
                    show pullback.snd Xsh.A_U.hom z0 = A_B.hom from rfl,
                    Over.w (xshFiberMap Xsh h_pb_fac), Over.map_obj_hom, ← Category.assoc]
                  dsimp only [e_pb_hom]; erw [pullback.lift_snd]; exact pullback.condition.symm)
            (by rw [Over.comp_left, Category.assoc]; dsimp only [e_pb_hom, e_pb_inv]
                erw [pullback.lift_snd, pullback.lift_snd]; rw [Over.id_left, Category.id_comp]))
          inv_hom_id := Over.OverMorphism.ext (pullback.hom_ext
            (by rw [Over.comp_left, Category.assoc]; dsimp only [e_pb_hom, e_pb_inv]
                erw [pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
                rw [Over.id_left, Category.id_comp]; exact xshFiberMap_comp_toFamily Xsh h_pb_fac)
            (by rw [Over.comp_left, Category.assoc]; dsimp only [e_pb_hom, e_pb_inv]
                erw [pullback.lift_snd, pullback.lift_snd]; rw [Over.id_left, Category.id_comp]; rfl)) }
      have he_pb_comp_hom : e_pb.hom.left ≫ ιφ_fib = ιφ_pb := by
        have he_pb_comp : e_pb.inv.left ≫ ιφ_pb = ιφ_fib := by
          dsimp [e_pb, e_pb_inv, ιφ_pb]; exact pullback.lift_fst _ _ _
        rw [← he_pb_comp, ← Category.assoc, ← Over.comp_left, e_pb.hom_inv_id, Over.id_left,
          Category.id_comp]
      let A_B'_hpic := (Over.pullback (specMap φ.toRingHom ≫ z0)).obj Xsh.A_U
      let ιφ_hpic : A_B'_hpic.left ⟶ A_B.left :=
        pullback.map _ _ _ _ (𝟙 Xsh.A_U.left) (specMap φ.toRingHom) (𝟙 _) (by simp) (by simp)
      let e_hpic_hom : A_B'_base ⟶ A_B'_hpic :=
        Over.homMk (pullback.lift (xshToFamily Xsh z0').left (pullback.snd Xsh.A_U.hom z0')
          (by have hw := Over.w (xshToFamily Xsh z0'); dsimp [A_B'_base, xshFiber] at hw
              exact hw.trans (congrArg (pullback.snd Xsh.A_U.hom _ ≫ ·) h_pb_fac.symm)))
          (by exact pullback.lift_snd _ _ _)
      let e_hpic_inv : A_B'_hpic ⟶ A_B'_base :=
        Over.homMk (pullback.lift (xshToFamily Xsh (specMap φ.toRingHom ≫ z0)).left
          (pullback.snd Xsh.A_U.hom (specMap φ.toRingHom ≫ z0))
          (by have hw := Over.w (xshToFamily Xsh (specMap φ.toRingHom ≫ z0))
              dsimp [A_B'_hpic, A_B'_base, xshFiber] at hw
              exact hw.trans (congrArg (pullback.snd Xsh.A_U.hom _ ≫ ·) h_pb_fac)))
          (by exact pullback.lift_snd _ _ _)
      let e_hpic : A_B'_base ≅ A_B'_hpic :=
        { hom := e_hpic_hom, inv := e_hpic_inv
          hom_inv_id := Over.OverMorphism.ext (pullback.hom_ext
            (by rw [Over.comp_left, Category.assoc]; dsimp only [e_hpic_hom, e_hpic_inv, Over.homMk_left]
                erw [pullback.lift_fst, pullback.lift_fst]; rfl)
            (by rw [Over.comp_left, Category.assoc]; dsimp only [e_hpic_hom, e_hpic_inv, Over.homMk_left]
                erw [pullback.lift_snd, pullback.lift_snd]; rfl))
          inv_hom_id := Over.OverMorphism.ext (pullback.hom_ext
            (by rw [Over.comp_left, Category.assoc]; dsimp only [e_hpic_hom, e_hpic_inv, Over.homMk_left]
                erw [pullback.lift_fst, pullback.lift_fst]; rfl)
            (by rw [Over.comp_left, Category.assoc]; dsimp only [e_hpic_hom, e_hpic_inv, Over.homMk_left]
                erw [pullback.lift_snd, pullback.lift_snd]; rfl)) }
      have he_hpic_comp : e_hpic.hom.left ≫ ιφ_hpic = ιφ_fib := by
        apply pullback.hom_ext
        · change (e_hpic.hom.left ≫ pullback.map _ _ _ _ _ _ _ _ _) ≫ pullback.fst Xsh.A_U.hom z0 = _
          rw [Category.assoc, pullback.lift_fst, Category.comp_id]
          dsimp [e_hpic, e_hpic_hom]; erw [pullback.lift_fst]
          exact (xshFiberMap_comp_toFamily Xsh h_pb_fac).symm
        · change (e_hpic.hom.left ≫ pullback.map _ _ _ _ _ _ _ _ _) ≫ pullback.snd Xsh.A_U.hom z0 = _
          rw [Category.assoc, pullback.lift_snd]
          dsimp [e_hpic, e_hpic_hom]; erw [pullback.lift_snd_assoc]
          exact (Over.w (xshFiberMap Xsh h_pb_fac)).symm
      have h_fib_k_eq : (xshFiberMap Xsh hq').left ≫ ιφ_fib = (xshFiberMap Xsh hq).left := by
        apply pullback.hom_ext
        · change ((xshFiberMap Xsh hq').left ≫ ιφ_fib) ≫ (xshToFamily Xsh z0).left =
              (xshFiberMap Xsh hq).left ≫ (xshToFamily Xsh z0).left
          rw [Category.assoc, show ιφ_fib = (xshFiberMap Xsh h_pb_fac).left from rfl,
            xshFiberMap_comp_toFamily, xshFiberMap_comp_toFamily, xshFiberMap_comp_toFamily]
        · change ((xshFiberMap Xsh hq').left ≫ ιφ_fib) ≫ A_B.hom =
              (xshFiberMap Xsh hq).left ≫ A_B.hom
          rw [Category.assoc, show ιφ_fib = (xshFiberMap Xsh h_pb_fac).left from rfl,
            Over.w (xshFiberMap Xsh h_pb_fac), Over.map_obj_hom,
            ← Category.assoc (xshFiberMap Xsh hq').left A_B'_base.hom (specMap φ.toRingHom),
            show (xshFiberMap Xsh hq').left ≫ A_B'_base.hom = (xshFiber Xsh x1).hom ≫ q_B' from
              (Over.w (xshFiberMap Xsh hq')).trans rfl,
            Category.assoc, hq_fac, Over.w (xshFiberMap Xsh hq)]
          rfl
      let L' := L₀.pull ιφ_fib
      have h2L' : 2 • L' = 0 := by dsimp [L']; rw [← map_nsmul, h2L₀, map_zero]
      have hL'_k : L'.pull (xshFiberMap Xsh hq').left = 0 := by
        dsimp [L']; rw [← Pic.pull_comp, h_fib_k_eq, hL₀_k]
      obtain ⟨y', hy'2, hy'_k, hy'_pair⟩ :=
        ih (Module.finrank k B') hB'_dim le_rfl π_B' L' h2L' hL'_k
      exact exists_twoTorsion_pairing_step hT Xsh hpic hx π_B π_B' φ hφ_surj ha_ne ha_soc
        hker_φ hker_sq hker_dim hker_π hq hq' h_pb_fac hq_fac L₀ h2L₀ hL₀_k
        (fun L hL ↦ by
          change L.pull ιφ_pb = 0
          rw [← he_pb_comp_hom, Pic.pull_comp, hL, map_zero])
        (fun L hL ↦ by
          change L.pull ιφ_hpic = 0
          have h_iso_eq : L.pull ιφ_hpic = (L.pull ιφ_fib).pull e_hpic.inv.left := by
            rw [← he_hpic_comp, ← Pic.pull_comp, ← Category.assoc e_hpic.inv.left,
              ← Over.comp_left, e_hpic.inv_hom_id, Over.id_left, Category.id_comp]
          rw [h_iso_eq, hL, map_zero])
        h_fib_k_eq y' hy'2 hy'_k hy'_pair

end Lib.HilbertModularForms.Geometry.Engine
