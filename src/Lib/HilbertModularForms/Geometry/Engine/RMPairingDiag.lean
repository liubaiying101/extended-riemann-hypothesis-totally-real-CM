module

public import Lib.HilbertModularForms.Geometry.Engine.RMShiftedTwoTorsionAction
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaStruct
import Lib.HilbertModularForms.Geometry.Engine.RMSpanningArc
import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaDimension
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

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

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xsh_odd_and_not_dvd_card
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (x₀ : Spec (.of k) ⟶ Xsh.U_sh.toScheme) :
    Odd (Nat.card (RMLevelIndex P e (r * r * n))) ∧
    ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n)) ∧
    ¬ p ∣ Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hM0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  let τ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
  have hcard1 : Nat.card (RMLevelIndex P e (r * r * n)) = ((r * r * n) ^ Module.finrank ℚ F * polDegree P e) ^ 2 := by
    obtain ⟨e1⟩ := nonempty_rmDualTorsion_addEquiv_prod P he hN0 τ; rw [← Nat.card_congr e1.toEquiv, card_rmDualTorsion P he hN0 τ]
  have hcard2 : Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) = ((r ^ i * (r * r * n)) ^ Module.finrank ℚ F * polDegree P e) ^ 2 := by
    obtain ⟨e2⟩ := nonempty_rmDualTorsion_addEquiv_prod P he hM0 τ; rw [← Nat.card_congr e2.toEquiv, card_rmDualTorsion P he hM0 τ]
  have h_uk : IsUnit ((Nat.card (RMLevelIndex P e (r * r * n)) : ℕ) : k) := by
    rw [← map_natCast (Spec.preimage (x₀ ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom)).hom]; exact hT.map _
  have h_nd1 : ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n)) := fun ⟨m, hm⟩ ↦ h_uk.ne_zero (by rw [hm, Nat.cast_mul, CharP.cast_eq_zero, zero_mul])
  have hr_dvd : r ∣ Nat.card (RMLevelIndex P e (r * r * n)) := hcard1 ▸ dvd_pow (dvd_mul_of_dvd_left
    (dvd_pow (dvd_mul_of_dvd_left (dvd_mul_right r r) n) Module.finrank_pos.ne') _) two_ne_zero
  refine ⟨hcard1 ▸ (((hr.mul hr).mul hn).pow.mul (odd_polDegree_of_isOddPolChoice he)).pow, h_nd1, fun hdvd ↦ ?_⟩
  rw [hcard2, show ((r ^ i * (r * r * n)) ^ Module.finrank ℚ F * polDegree P e) ^ 2 = ((r ^ i) ^ Module.finrank ℚ F) ^ 2 *
    ((r * r * n) ^ Module.finrank ℚ F * polDegree P e) ^ 2 by ring, ← hcard1] at hdvd
  rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with h1 | h2
  · exact h_nd1 ((Fact.out : p.Prime).dvd_of_dvd_pow ((Fact.out : p.Prime).dvd_of_dvd_pow ((Fact.out : p.Prime).dvd_of_dvd_pow h1)) |>.trans hr_dvd)
  · exact h_nd1 h2

lemma xsh_eq_zero_of_pairing_eq_zero [IsNoetherianRing O]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {x₀ : Spec (.of k) ⟶ Xsh.U_sh.toScheme} (hx : xshHasSpanningCoords Xsh x₀)
    {S : Scheme} {b : S ⟶ Spec (.of k)}
    {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {t : Spec (.of B) ⟶ S} (y : Over.mk t ⟶ xshFiber Xsh (b ≫ x₀)) (m : ℕ)
    {D : CommRingCat} (a : Spec D ⟶ Spec (.of B)) [Nontrivial D]
    (h_pow_zero : p ^ m • (Over.homMk a : Over.mk (a ≫ t) ⟶ Over.mk t) ≫ y = 0)
    (h_ker : ∀ ⦃T : Over S⦄ (u : T ⟶ Over.mk t) (w : T ⟶ xshFiber Xsh (b ≫ x₀)),
      (xshFiberBundle Xsh (b ≫ x₀)).picClass.pairing (u ≫ y) w = 0) :
    y = 0 := by
  let t' : Spec (.of B) ⟶ Xsh.U_sh.toScheme := t ≫ b ≫ x₀
  let hbc := xshFiberMap_isGroupBaseChange Xsh (rfl : t ≫ (b ≫ x₀) = t')
  obtain ⟨z, rfl⟩ := (hbc.pointEquiv (T := .mk (𝟙 _))).surjective y
  have h_pair : (xshFiberBundle Xsh t').picClass.pairing
      (SemiCartesianMonoidalCategory.toUnit (xshFiber Xsh t') ≫ z) (𝟙 (xshFiber Xsh t')) = 0 := by
    rw [← xshFiberBundle_pull Xsh (rfl : t ≫ (b ≫ x₀) = t')]
    simpa [Pic.pairing, hbc.atPoint_picClass_pull, LinearEquiv.map_add, LinearEquiv.map_zero,
      show hbc.pointEquiv (SemiCartesianMonoidalCategory.toUnit (xshFiber Xsh t') ≫ z) = (Over.homMk
        (xshFiber Xsh t').hom rfl : (Over.map t).obj (xshFiber Xsh t') ⟶ .mk t) ≫ hbc.pointEquiv z from
        OverMorphism.ext (Category.assoc _ _ _), show hbc.pointEquiv (𝟙 (xshFiber Xsh t')) = xshFiberMap Xsh
        (rfl : t ≫ (b ≫ x₀) = t') from OverMorphism.ext (Category.id_comp _)] using
      h_ker (Over.homMk (xshFiber Xsh t').hom rfl) (xshFiberMap Xsh (rfl : t ≫ (b ≫ x₀) = t'))
  obtain ⟨_, h_theta⟩ := exists_xsh_isThetaStructure hT Xsh t' (isGroupBaseChange_counit (O := 𝓞 F) t')
  obtain ⟨h_const, h_span⟩ := xsh_hasSpanningCoords_of_eq Xsh hx (Category.assoc t b x₀)
  have h_card : Nat.card (RMLevelIndex P e (r * r * n)) • z = 0 := h_theta.card_nsmul_eq_zero_of_isTranslationLift
    h_const h_span (Xsh.embeds.of_isPullback (isGroupBaseChange_counit (O := 𝓞 F) t').isPullback)
    (exists_isTranslationLift_iff.mpr h_pair).choose_spec
  let z₀ : Over.mk a ⟶ xshFiber Xsh t' := SemiCartesianMonoidalCategory.toUnit (Over.mk a) ≫ z
  have h_pow : p ^ m • z₀ = 0 := by
    apply hbc.pointEquiv.injective; rw [map_nsmul, LinearEquiv.map_zero, show hbc.pointEquiv z₀ =
      (Over.homMk a : Over.mk (a ≫ t) ⟶ Over.mk t) ≫ hbc.pointEquiv z from OverMorphism.ext (Category.assoc _ _ _)]
    exact h_pow_zero
  exact hbc.pointEquiv.map_eq_zero_iff.mpr <| eq_zero_of_nsmul_eq_zero_of_comp_eq_zero
    (xshFiber_smoothOfRelativeDimension Xsh t') h_theta.isUnit_card h_card
    ((nsmul_eq_zero_iff_of_coprime ((Fact.out : p.Prime).coprime_pow_of_not_dvd (xsh_odd_and_not_dvd_card hT Xsh x₀).2.1)).mp
      ⟨by change _ • (SemiCartesianMonoidalCategory.toUnit _ ≫ z) = 0; rw [← comp_nsmul, h_card, AddMonObj.comp_zero], h_pow⟩)

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xsh_pairing_diag
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {B : Type} [CommRing B] [IsLocalRing B] (t : Spec (.of B) ⟶ Xsh.U_sh.toScheme)
    {A₀ : Over (Spec (.of B))} (v : A₀ ⟶ xshFiber Xsh t) :
    (xshFiberBundle Xsh t).picClass.pairing v v = 2 • (xshFiberBundle Xsh t).picClass.pull v.left := by
  have hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) t
  have h := (xsh_picClass_neg_and_pairing_diag Xsh (hbc.pointEquiv v)).2
  simp only [Pic.pairing, ← map_add hbc.pointEquiv, ← map_zero hbc.pointEquiv, ← hbc.atPoint_picClass_pull] at h
  have h00 : (xshFiberBundle Xsh t).picClass.atPoint (0 : A₀ ⟶ xshFiber Xsh t) = 0 := by
    have hz : (0 : A₀ ⟶ xshFiber Xsh t) =
        SemiCartesianMonoidalCategory.toUnit A₀ ≫ (0 : 𝟙_ (Over (Spec (.of B))) ⟶ xshFiber Xsh t) := by
      simp
    have h_triv : (xshFiberBundle Xsh t).picClass.pull (0 : 𝟙_ (Over (Spec (.of B))) ⟶ xshFiber Xsh t).left = 0 :=
      Pic.eq_zero_of_isLocalRing _
    rw [hz, Pic.atPoint, Over.comp_left, Pic.pull_comp, h_triv, map_zero]
  change (xshFiberBundle Xsh t).picClass.atPoint (v + v) - (xshFiberBundle Xsh t).picClass.atPoint v -
      (xshFiberBundle Xsh t).picClass.atPoint v + (xshFiberBundle Xsh t).picClass.atPoint 0 =
    2 • ((xshFiberBundle Xsh t).picClass.atPoint v - (xshFiberBundle Xsh t).picClass.atPoint 0) at h
  rw [h00, sub_zero] at h
  simp only [Pic.pairing, h00, add_zero]
  simpa [Pic.atPoint, ← Pic.pull_comp] using h

lemma pairing_toUnit_comp_eq_sub {B : Type} [CommRing B] [IsLocalRing B]
    {A : Over (Spec (.of B))} [AddObj A] (c : Pic A.left)
    (y : 𝟙_ (Over (Spec (.of B))) ⟶ A) :
    c.pairing (SemiCartesianMonoidalCategory.toUnit A ≫ y) (𝟙 A) =
      c.pull (translation y).left - c := by
  have h1 : c.atPoint (SemiCartesianMonoidalCategory.toUnit A ≫ y) = 0 := by
    have h_triv : c.pull y.left = 0 := Pic.eq_zero_of_isLocalRing _
    rw [Pic.atPoint, Over.comp_left, Pic.pull_comp, h_triv, map_zero]
  have h0 : c.atPoint (0 : A ⟶ A) = 0 := by
    have hz : (0 : A ⟶ A) = SemiCartesianMonoidalCategory.toUnit A ≫ 0 := by rw [AddMonObj.comp_zero]
    have h_triv0 : c.pull (0 : 𝟙_ (Over (Spec (.of B))) ⟶ A).left = 0 := Pic.eq_zero_of_isLocalRing _
    rw [hz, Pic.atPoint, Over.comp_left, Pic.pull_comp, h_triv0, map_zero]
  have h_id_left : (𝟙 A : A ⟶ A).left = 𝟙 A.left := rfl
  rw [Pic.pairing, h1, h0]
  simp [Pic.atPoint, h_id_left, translation, add_comm]

lemma isThetaStructure_pull_translation_twoTorsion
    {B : Type} [CommRing B] [IsLocalRing B] {A : Over (Spec (.of B))} [AddObj A]
    {H : Type} [AddCommGroup H] {Lg : AddSubgroup H}
    {η : H →+ (𝟙_ (Over (Spec (.of B))) ⟶ A)}
    {N : LineBundle A.left H} {hN : N.IsLinearSystem} {c : H → AddChar H B}
    (hθ : IsThetaStructure Lg η hN c) (h_span : Submodule.span B (Set.range (coordSection hN)) = ⊤)
    {t : 𝟙_ (Over (Spec (.of B))) ⟶ A} (ht2 : (2 : ℕ) • t = 0) :
    IsThetaStructure Lg η (hN.pull (translation t).left) c ∧
      Submodule.span B (Set.range (coordSection (hN.pull (translation t).left))) = ⊤ := by
  have h_inv : translation t ≫ translation t = 𝟙 A := by
    rw [translation_add, ← two_nsmul, ht2]; simp [translation]
  let N' := N.pull (translation t).left
  have hN'_eq : N = N'.pull (translation t).left := by
    dsimp [N']; rw [← LineBundle.pull_comp, ← Over.comp_left, h_inv, Over.id_left, LineBundle.pull_id]
  let T : N.H0 B →ₗ[B] N'.H0 B := pullSections (.id B) (by simp [(translation t).w]) rfl
  let T_inv : N'.H0 B →ₗ[B] N.H0 B := pullSections (.id B) (by simp [(translation t).w]) hN'_eq
  have hT_lift : IsSectionLift N' N (translation t).left T := isSectionLift_pullSections ..
  have hTinv_lift : IsSectionLift N N' (translation t).left T_inv := isSectionLift_pullSections ..
  have hT_coord (j : H) : T (coordSection hN j) = coordSection (hN.pull (translation t).left) j := by
    ext i A' s; rfl
  have hTinv_coord (j : H) : T_inv (coordSection (hN.pull (translation t).left) j) = coordSection hN j := by
    ext i A' s
    change N.transition i j A' ((s ≫ (translation t).left) ≫ (translation t).left) = N.transition i j A' s
    rw [Category.assoc, ← Over.comp_left, h_inv, Over.id_left, Category.comp_id]
  have h_span' : Submodule.span B (Set.range (coordSection (hN.pull (translation t).left))) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun v ↦ ?_
    have hv := Submodule.eq_top_iff'.mp h_span (T_inv v)
    have hTT (x : N'.H0 B) : T (T_inv x) = x := by
      ext i A' s
      change x.val i A' (s ≫ (translation t).left ≫ (translation t).left) = x.val i A' s
      rw [← Over.comp_left, h_inv, Over.id_left, Category.comp_id]
    rw [← hTT v]
    have h_map := Submodule.mem_map_of_mem (f := T) hv
    rwa [Submodule.map_span, ← Set.range_comp, show (T ∘ coordSection hN) =
      coordSection (hN.pull (translation t).left) from funext hT_coord] at h_map
  refine ⟨⟨hθ.neg_eq_swap, fun m s ↦ ?_, fun s hs ↦ ?_, hθ.isUnit_card, hθ.sum_sq_eq_zero⟩, h_span'⟩
  · obtain ⟨Φ, hΦ_lift, hΦ_coord⟩ := hθ.theta_law m s
    let Φ' : Module.End B (N'.H0 B) := T ∘ₗ Φ ∘ₗ T_inv
    refine ⟨Φ', ?_, fun u ↦ by
      dsimp only [Φ', LinearMap.comp_apply]
      rw [hTinv_coord, hΦ_coord, map_smul, hT_coord]⟩
    have hm_t : (m : ℤ) • t + t = 0 := by
      rcases Int.units_eq_one_or m with rfl | rfl
      · simpa [two_nsmul] using ht2
      · simp
    have h1 : translation t ≫ ((m : ℤ) • 𝟙 A) = ((m : ℤ) • 𝟙 A) ≫ translation ((m : ℤ) • t) := by
      rcases Int.units_eq_one_or m with rfl | rfl
      · simp
      · simp only [Units.val_neg, Units.val_one, neg_one_smul, translation]
        have hl : (𝟙 A + SemiCartesianMonoidalCategory.toUnit A ≫ t) ≫ (-𝟙 A) =
            -𝟙 A + -(SemiCartesianMonoidalCategory.toUnit A ≫ t) := by
          rw [add_comp, Category.id_comp]
          exact congrArg (-𝟙 A + ·) (by
            rw [AddGrpObj.comp_neg _ (𝟙 A), Category.comp_id])
        have hr : (-𝟙 A) ≫ (𝟙 A + SemiCartesianMonoidalCategory.toUnit A ≫ (-t)) =
            -𝟙 A + -(SemiCartesianMonoidalCategory.toUnit A ≫ t) := by
          rw [comp_add]
          exact congrArg₂ (· + ·)
            (by rw [AddGrpObj.neg_comp (𝟙 A) (𝟙 A), Category.id_comp])
            (by rw [← Category.assoc,
                  Subsingleton.elim ((-𝟙 A) ≫ SemiCartesianMonoidalCategory.toUnit A)
                    (SemiCartesianMonoidalCategory.toUnit A),
                  AddGrpObj.comp_neg])
        exact hl.trans hr.symm
    have h_conj : ((translation t).left ≫ (((m : ℤ) • 𝟙 A) ≫ translation (η s)).left) ≫
        (translation t).left = (((m : ℤ) • 𝟙 A) ≫ translation (η s)).left := by
      simp only [← Over.comp_left]
      congr 1
      calc (translation t ≫ ((m : ℤ) • 𝟙 A) ≫ translation (η s)) ≫ translation t
          = ((translation t ≫ ((m : ℤ) • 𝟙 A)) ≫ translation (η s)) ≫ translation t := by
              rw [← Category.assoc (translation t)]
        _ = ((((m : ℤ) • 𝟙 A) ≫ translation ((m : ℤ) • t)) ≫ translation (η s)) ≫
              translation t := by rw [h1]
        _ = ((m : ℤ) • 𝟙 A) ≫
              (translation ((m : ℤ) • t) ≫ translation (η s) ≫ translation t) := by
              simp only [Category.assoc]
        _ = ((m : ℤ) • 𝟙 A) ≫ translation ((m : ℤ) • t + η s + t) := by
              rw [translation_add, translation_add, add_assoc]
        _ = ((m : ℤ) • 𝟙 A) ≫ translation (η s) := by
              rw [show (m : ℤ) • t + η s + t = η s + ((m : ℤ) • t + t) by abel, hm_t, add_zero]
    rw [← h_conj]
    exact (hT_lift.comp hΦ_lift).comp hTinv_lift
  · simpa [hT_coord] using congrArg T (hθ.coordSection_eq_of_mem s hs)

/-! ### Shifted 2-torsion density and global level-coordinate identity -/

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma rmShiftedNSMulHom_toOverHom
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) (m : ℕ) :
    (AbelianScheme.toOverHom (rmShiftedNSMulHom Xsh m) : Xsh.A_U ⟶ Xsh.A_U) = m • 𝟙 Xsh.A_U := by
  have h : AbelianScheme.toOverHom (rmShiftedNSMulHom Xsh m) =
      (((m : 𝓞 F) • 𝟙 Xsh.A_U : Xsh.A_U ⟶ Xsh.A_U) :
        (rmShiftedAbelianScheme Xsh).toOver ⟶ (rmShiftedAbelianScheme Xsh).toOver) :=
    AbelianScheme.toOverHom_homMk (A := rmShiftedAbelianScheme Xsh)
      (B := rmShiftedAbelianScheme Xsh) ((m : 𝓞 F) • 𝟙 Xsh.A_U)
      (IsAddMonHom.zero_hom ((m : 𝓞 F) • 𝟙 Xsh.A_U))
      (IsAddMonHom.add_hom ((m : 𝓞 F) • 𝟙 Xsh.A_U))
  exact h.trans (Nat.cast_smul_eq_nsmul (𝓞 F) m (𝟙 Xsh.A_U))

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma rmShiftedNSMulHom_comp
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) (m : ℕ)
    {Y : Over Xsh.U_sh.toScheme} (h : Y ⟶ Xsh.A_U) :
    (h : Y ⟶ (rmShiftedAbelianScheme Xsh).toOver) ≫
      AbelianScheme.toOverHom (rmShiftedNSMulHom Xsh m) = m • h := by
  have h1 : h ≫ (m • 𝟙 Xsh.A_U) = m • h := by rw [comp_nsmul, Category.comp_id]
  exact (congrArg (fun k : Xsh.A_U ⟶ Xsh.A_U ↦ h ≫ k)
    (rmShiftedNSMulHom_toOverHom Xsh m)).trans h1

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma rmShiftedNSMulHom_kernel_eq
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) (m : ℕ)
    {Y : Over Xsh.U_sh.toScheme}
    (h₁ : Y ⟶ (AbelianScheme.toGrpFunctor.obj (rmShiftedAbelianScheme Xsh)).X)
    (h₂ : Y ⟶ Xsh.A_U) (heq : h₁.left = h₂.left) (hw : m • h₂ = 0) :
    h₁ ≫ (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh m)).hom.hom =
      SemiCartesianMonoidalCategory.toUnit Y ≫ MonObj.one := by
  have h_left : (h₁ ≫ (AbelianScheme.toGrpFunctor.map (rmShiftedNSMulHom Xsh m)).hom.hom).left =
      (h₂ ≫ (m • 𝟙 Xsh.A_U)).left := by
    rw [Over.comp_left, Over.comp_left, AbelianScheme.toGrpFunctor_map_hom_hom,
      show (AbelianScheme.toOverHom (rmShiftedNSMulHom Xsh m)).left = (m • 𝟙 Xsh.A_U).left from
        congrArg Over.Hom.left (rmShiftedNSMulHom_toOverHom Xsh m), heq]
    rfl
  have h_zero : h₂ ≫ (m • 𝟙 Xsh.A_U) =
      SemiCartesianMonoidalCategory.toUnit Y ≫ (AddMonObj.zero : 𝟙_ _ ⟶ Xsh.A_U) := by
    rw [comp_nsmul, Category.comp_id, hw]; exact (AddMonObj.comp_zero _).symm
  exact Over.OverMorphism.ext ((h_left.trans (congrArg Over.Hom.left h_zero)).trans rfl)

end Lib.HilbertModularForms.Geometry.Engine
