module

public import Lib.HilbertModularForms.Geometry.Engine.RMShiftedTwoTorsionAction
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaStruct
import Lib.HilbertModularForms.Geometry.Engine.RMOverPbIso
import Lib.HilbertModularForms.Geometry.Engine.RMPairingDiag
import Lib.HilbertModularForms.Geometry.Engine.RMSqZeroTwoNsmul
import Lib.HilbertModularForms.Geometry.Engine.RMTwoTorsionPairing
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma

/-!
# Pairing and Two-Torsion Shift `δ` for Artinian Local Rigidity

Extracts `xsh_dualNumber_red_pt` and `xsh_dualNumber_delta` from
`xsh_dualNumber_rigidity_over_artinianLocal`.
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

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma xsh_dualNumber_red_pt
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {k : Type} [Field k] {B : Type} [CommRing B] [IsLocalRing B] [Algebra k B]
    (π_B : B →ₐ[k] k)
    {x1 : Spec (.of k) ⟶ Xsh.U_sh.toScheme}
    {z0 z1 : Spec (.of B) ⟶ Xsh.U_sh.toScheme}
    (hq0 : specMap π_B.toRingHom ≫ z0 = x1)
    (hq1 : specMap π_B.toRingHom ≫ z1 = x1)
    (ν : ((rmShiftedAbelianScheme Xsh).baseChange z0).toOver ⟶
      ((rmShiftedAbelianScheme Xsh).baseChange z1).toOver)
    (hν_red :
      (Over.pullback (specMap π_B.toRingHom)).map ν ≫
        (Over.pullbackComp (specMap π_B.toRingHom) z1).inv.app Xsh.A_U ≫
        eqToHom (congrArg (fun u ↦ (Over.pullback u).obj Xsh.A_U) hq1) =
      (Over.pullbackComp (specMap π_B.toRingHom) z0).inv.app Xsh.A_U ≫
        eqToHom (congrArg (fun u ↦ (Over.pullback u).obj Xsh.A_U) hq0))
    {T : Over (Spec (.of k))} (v : (Over.map (specMap π_B.toRingHom)).obj T ⟶ xshFiber Xsh z0) :
    let hbc0 := xshFiberMap_isGroupBaseChange Xsh hq0
    let hbc1 := xshFiberMap_isGroupBaseChange Xsh hq1
    v ≫ (ν : xshFiber Xsh z0 ⟶ xshFiber Xsh z1) = hbc1.pointEquiv (hbc0.pointEquiv.symm v) ∧
      (xshFiberBundle Xsh z1).picClass.atPoint (v ≫ (ν : xshFiber Xsh z0 ⟶ xshFiber Xsh z1)) =
        (xshFiberBundle Xsh z0).picClass.atPoint v := by
  let q_B := specMap π_B.toRingHom
  let A0 := xshFiber Xsh z0
  let A1 := xshFiber Xsh z1
  let ν_fib : A0 ⟶ A1 := ν
  let hbc0 := xshFiberMap_isGroupBaseChange Xsh hq0
  let hbc1 := xshFiberMap_isGroupBaseChange Xsh hq1
  let pb0 : (Over.map q_B).obj ((Over.pullback q_B).obj A0) ⟶ A0 :=
    (Over.mapPullbackAdj q_B).counit.app A0
  let iso0 : (Over.pullback q_B).obj A0 ⟶ xshFiber Xsh x1 :=
    (Over.pullbackComp q_B z0).inv.app Xsh.A_U ≫
      eqToHom (congrArg (fun u ↦ (Over.pullback u).obj Xsh.A_U) hq0)
  let iso1 : (Over.pullback q_B).obj A1 ⟶ xshFiber Xsh x1 :=
    (Over.pullbackComp q_B z1).inv.app Xsh.A_U ≫
      eqToHom (congrArg (fun u ↦ (Over.pullback u).obj Xsh.A_U) hq1)
  have hiso0 : (Over.map q_B).map iso0 ≫ xshFiberMap Xsh hq0 = pb0 := by
    apply Over.OverMorphism.ext
    change iso0.left ≫ (xshFiberMap Xsh hq0).left = pb0.left
    refine (isGroupBaseChange_counit (O := 𝓞 F) z0).isPullback.hom_ext
      ?_ (((Over.map q_B).map iso0 ≫ xshFiberMap Xsh hq0).w.trans pb0.w.symm)
    have hl : (xshFiberMap Xsh hq0).left ≫ (xshToFamily Xsh z0).left = (xshToFamily Xsh x1).left :=
      xshFiberMap_comp_toFamily Xsh hq0
    change iso0.left ≫ (xshFiberMap Xsh hq0).left ≫ (xshToFamily Xsh z0).left =
      pb0.left ≫ (xshToFamily Xsh z0).left
    rw [hl]
    exact overPbIso_counit Xsh.A_U hq0
  have h_comm_ν : (Over.map q_B).map ((Over.pullback q_B).map ν_fib) ≫
        (Over.mapPullbackAdj q_B).counit.app A1 =
      (Over.mapPullbackAdj q_B).counit.app A0 ≫ ν_fib :=
    (Over.mapPullbackAdj q_B).counit.naturality ν_fib
  let w₀ : T ⟶ (Over.pullback q_B).obj A0 := (Over.mapPullbackAdj q_B).homEquiv T A0 v
  have hw₀ : (Over.map q_B).map w₀ ≫ pb0 = v := by
    change ((Over.mapPullbackAdj q_B).homEquiv T A0).symm w₀ = v
    exact Equiv.symm_apply_apply _ _
  have hw₀' : (Over.map q_B).map (w₀ ≫ iso0) ≫ xshFiberMap Xsh hq0 = v := by
    rw [(Over.map q_B).map_comp, Category.assoc, hiso0, hw₀]
  have h_symm : hbc0.pointEquiv.symm v = w₀ ≫ iso0 := hbc0.pointEquiv.symm_apply_eq.mpr hw₀'.symm
  have h1 : v ≫ ν_fib = hbc1.pointEquiv (hbc0.pointEquiv.symm v) := by
    rw [h_symm, ← hw₀, Category.assoc, ← h_comm_ν, ← Category.assoc, ← (Over.map q_B).map_comp]
    change (Over.map q_B).map (w₀ ≫ (Over.pullback q_B).map ν_fib) ≫
      (Over.mapPullbackAdj q_B).counit.app A1 = _
    have hiso1 : (Over.mapPullbackAdj q_B).counit.app A1 =
        (Over.map q_B).map iso1 ≫ xshFiberMap Xsh hq1 := by
      apply Over.OverMorphism.ext
      refine (isGroupBaseChange_counit (O := 𝓞 F) z1).isPullback.hom_ext ?_
        (((Over.mapPullbackAdj q_B).counit.app A1).w.trans
          ((Over.map q_B).map iso1 ≫ xshFiberMap Xsh hq1).w.symm)
      have hl : (xshFiberMap Xsh hq1).left ≫ (xshToFamily Xsh z1).left = (xshToFamily Xsh x1).left :=
        xshFiberMap_comp_toFamily Xsh hq1
      change ((Over.mapPullbackAdj q_B).counit.app A1).left ≫ (xshToFamily Xsh z1).left =
        iso1.left ≫ (xshFiberMap Xsh hq1).left ≫ (xshToFamily Xsh z1).left
      rw [hl]
      exact (overPbIso_counit Xsh.A_U hq1).symm
    rw [hiso1, ← Category.assoc, ← (Over.map q_B).map_comp, Category.assoc]
    have hν_eq : w₀ ≫ (Over.pullback q_B).map ν_fib ≫ iso1 = w₀ ≫ iso0 := by
      rw [← Category.assoc]; exact congrArg (w₀ ≫ ·) hν_red
    rw [hν_eq]
    rfl
  refine ⟨h1, ?_⟩
  rw [h1, ← hbc1.atPoint_picClass_pull, xshFiberBundle_pull Xsh hq1,
    ← xshFiberBundle_pull Xsh hq0, hbc0.atPoint_picClass_pull]
  simp only [LinearEquiv.apply_symm_apply]

lemma xsh_dualNumber_delta [IsNoetherianRing O]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (hpic : RMPicSqZeroBound Xsh)
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {B : Type} [CommRing B] [IsLocalRing B] [Algebra k B] [FiniteDimensional k B]
    (π_B : B →ₐ[k] k)
    {x1 : Spec (.of k) ⟶ Xsh.U_sh.toScheme} (hx : xshHasSpanningCoords Xsh x1)
    {z1 : Spec (.of B) ⟶ Xsh.U_sh.toScheme}
    (hq0 : specMap π_B.toRingHom ≫ (specMap (algebraMap k B) ≫ x1) = x1)
    (hq1 : specMap π_B.toRingHom ≫ z1 = x1)
    (ν : ((rmShiftedAbelianScheme Xsh).baseChange (specMap (algebraMap k B) ≫ x1)).toOver ⟶
      ((rmShiftedAbelianScheme Xsh).baseChange z1).toOver)
    [IsMonHom ν]
    (hν_red :
      (Over.pullback (specMap π_B.toRingHom)).map ν ≫
        (Over.pullbackComp (specMap π_B.toRingHom) z1).inv.app Xsh.A_U ≫
        eqToHom (congrArg (fun u ↦ (Over.pullback u).obj Xsh.A_U) hq1) =
      (Over.pullbackComp (specMap π_B.toRingHom) (specMap (algebraMap k B) ≫ x1)).inv.app Xsh.A_U ≫
        eqToHom (congrArg (fun u ↦ (Over.pullback u).obj Xsh.A_U) hq0)) :
    let A0 := xshFiber Xsh (specMap (algebraMap k B) ≫ x1)
    let c₀ := (xshFiberBundle Xsh (specMap (algebraMap k B) ≫ x1)).picClass
    let c₁ := (xshFiberBundle Xsh z1).picClass
    ∃ δ : 𝟙_ (Over (Spec (.of B))) ⟶ A0,
      (2 : ℕ) • δ = 0 ∧
      c₀.pairing (SemiCartesianMonoidalCategory.toUnit A0 ≫ δ) (𝟙 A0) =
        c₀ - c₁.pull (show A0.left ⟶ (xshFiber Xsh z1).left from ν.left) := by
  let q_B : Spec (.of k) ⟶ Spec (.of B) := specMap π_B.toRingHom
  have hker_π : RingHom.ker π_B.toRingHom = IsLocalRing.maximalIdeal B :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective π_B.toRingHom
      fun x ↦ ⟨algebraMap k B x, by simp⟩)
  obtain ⟨M, hM⟩ := finiteLocal_maximalIdeal_pow_eq_bot π_B
  let M1 := max M 1
  let A0 := xshFiber Xsh (specMap (algebraMap k B) ≫ x1)
  let A1 := xshFiber Xsh z1
  let ν_fib : A0 ⟶ A1 := ν
  let _ : IsAdditive ν_fib :=
    { zero_hom := by
        have h0 : (AddMonObj.zero : 𝟙_ (Over (Spec (.of B))) ⟶ A0) = 0 := by
          rw [Hom.zero_def, Subsingleton.elim (SemiCartesianMonoidalCategory.toUnit (𝟙_ _)) (𝟙 _),
            Category.id_comp]
        have h0' : (AddMonObj.zero : 𝟙_ (Over (Spec (.of B))) ⟶ A1) = 0 := by
          rw [Hom.zero_def, Subsingleton.elim (SemiCartesianMonoidalCategory.toUnit (𝟙_ _)) (𝟙 _),
            Category.id_comp]
        rw [h0, h0', ← xshFiber_one_eq_zero Xsh (specMap (algebraMap k B) ≫ x1),
          ← xshFiber_one_eq_zero Xsh z1]
        exact IsMonHom.one_hom (f := ν)
      add_hom := by delta pullbackAddObj; exact IsMonHom.mul_hom (f := ν) }
  let c₀ := (xshFiberBundle Xsh (specMap (algebraMap k B) ≫ x1)).picClass
  let c₁ := (xshFiberBundle Xsh z1).picClass
  let hbc0 := xshFiberMap_isGroupBaseChange Xsh hq0
  let hbc1 := xshFiberMap_isGroupBaseChange Xsh hq1
  have h_red_pt {T : Over (Spec (.of k))} (v : (Over.map q_B).obj T ⟶ A0) :=
    xsh_dualNumber_red_pt Xsh π_B hq0 hq1 ν hν_red v
  have hB_char : (p : B) = 0 := by
    rw [← map_natCast (algebraMap k B) p, CharP.cast_eq_zero k p, map_zero]
  have hB_sp_char : (p : Γ(Spec (.of B), ⊤)) = 0 := by
    simpa using congr((Scheme.ΓSpecIso (.of B)).inv $hB_char)
  have hfrob_B_factor : ∀ (r : ℕ), M ≤ p ^ r →
      specMap (xshPowIterRingHom (.of B) p hB_char r).hom =
        (specMap (algebraMap k B) ≫ specMap (xshPowIterRingHom (.of k) p (CharP.cast_eq_zero k p) r).hom) ≫ q_B := by
    intro r hr_le
    dsimp [q_B, specMap]; rw [← Spec.map_comp, ← Spec.map_comp]; congr 1
    apply CommRingCat.hom_ext; ext b
    change xshPowIterRingHom (.of B) p hB_char r b =
      algebraMap k B (xshPowIterRingHom (.of k) p (CharP.cast_eq_zero k p) r (π_B b))
    rw [xshPowIterRingHom_apply, xshPowIterRingHom_apply]
    let m := b - algebraMap k B (π_B b)
    have hm_mem : m ∈ IsLocalRing.maximalIdeal B := by rw [← hker_π, RingHom.mem_ker]; simp [m]
    have hm_pow : m ^ (p ^ r) = 0 :=
      Ideal.mem_bot.mp (((Ideal.pow_le_pow_right hr_le).trans hM.le) (Ideal.pow_mem_pow hm_mem (p ^ r)))
    have h_add_pow : ∀ (n : ℕ) (x y : B), (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) := by
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
        intro x y; rw [pow_succ, pow_mul, ihn]
        change (xshPowRingHom B p hB_char) (x ^ p ^ n + y ^ p ^ n) = _
        rw [map_add]; simp [xshPowRingHom, pow_mul]
    have hb_eq : b = algebraMap k B (π_B b) + m := by dsimp [m]; ring
    conv_lhs => rw [hb_eq, h_add_pow, hm_pow, add_zero, ← map_pow]
  let r₀ := M1
  have hr₀_le : M ≤ p ^ r₀ := by
    have h1 : M ≤ r₀ := le_max_left M 1
    have h2 : r₀ < 2 ^ r₀ := Nat.lt_two_pow_self
    have h3 : 2 ^ r₀ ≤ p ^ r₀ := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le r₀
    omega
  have hpr₀_ne : p ^ r₀ ≠ 0 := pow_ne_zero r₀ (Fact.out : p.Prime).ne_zero
  let q_pow := p ^ r₀
  have h_pair_eq : ∀ {T : Over (Spec (.of B))} (y w : T ⟶ A0),
      c₁.pairing (y ≫ ν_fib) (w ≫ ν_fib) = c₀.pairing y w := by
    intro T y w
    have := xsh_isIsogeny_nsmul Xsh (specMap (algebraMap k B) ≫ x1) hpr₀_ne
    have : Flat (q_pow • 𝟙 A0).left := inferInstance
    have : Surjective (q_pow • 𝟙 A0).left := inferInstance
    have : QuasiCompact (q_pow • 𝟙 A0).left := inferInstance
    refine (pairing_eq_of_fpqc_cover
      (xshFiberMap_isGroupBaseChange Xsh (rfl : specMap (algebraMap k B) ≫ x1 = _)).isPullback
      (q_pow • 𝟙 A0) (𝟙 A0) (𝟙 A0) ν_fib ν_fib (fun T₀ y₀ w₀ ↦ ?_) y w).symm
    let T₀_k : Over (Spec (.of k)) := Over.mk (T₀.hom ≫ specMap (algebraMap k B))
    let T_red : Over (Spec (.of k)) := Over.mk (T₀.hom ≫ specMap (algebraMap k B) ≫
      specMap (xshPowIterRingHom (.of k) p (CharP.cast_eq_zero k p) r₀).hom)
    let Fr_left : T₀.left ⟶ T₀.left := xshFrobPow T₀.left p (xsh_over_charP T₀_k) r₀
    have hFr_w : Fr_left ≫ T₀.hom = T_red.hom ≫ q_B := by
      have hnat := xshFrobPow_naturality (xsh_over_charP T₀_k) hB_sp_char T₀.hom r₀
      change Fr_left ≫ T₀.hom = T₀.hom ≫ xshFrobPow (Spec (.of B)) p hB_sp_char r₀ at hnat
      rw [hnat, ← xsh_Spec_map_powIter (.of B) p hB_char r₀, hfrob_B_factor r₀ hr₀_le]
      simp [T_red, Category.assoc]
    let Fr : (Over.map q_B).obj T_red ⟶ T₀ := Over.homMk Fr_left hFr_w
    have h_frob_at {z' : Spec (.of B) ⟶ Xsh.U_sh.toScheme} (v : T₀ ⟶ xshFiber Xsh z') :
        q_pow • (xshFiberBundle Xsh z').picClass.atPoint v =
          (xshFiberBundle Xsh z').picClass.atPoint (Fr ≫ v) := by
      let Lv := (Xsh.N_U.pull (xshToFamily Xsh z').left).pull v.left
      have hLv : Lv.IsLinearSystem :=
        (Xsh.embeds.isLinearSystem.pull (xshToFamily Xsh z').left).pull v.left
      dsimp only [Pic.atPoint]
      change q_pow • ((xshFiberBundle Xsh z').picClass.pull v.left) =
        (xshFiberBundle Xsh z').picClass.pull (Fr ≫ v).left
      rw [show (xshFiberBundle Xsh z').picClass.pull v.left = Lv.picClass from
          (Pic.pull_picClass _ v.left).symm,
        xsh_picClass_pull_frobPow T₀_k hLv r₀]
      erw [show Lv.picClass.pull Fr_left = (Lv.pull Fr_left).picClass from
        (Pic.pull_picClass Lv Fr_left).symm]
      dsimp only [Lv]; erw [← LineBundle.pull_comp]
    rw [Category.comp_id, Category.comp_id, comp_nsmul, Category.comp_id,
      (xshFiberBundle_parallelogram Xsh (specMap (algebraMap k B) ≫ x1)).pairing_nsmul_left,
      ← Category.assoc, comp_nsmul, Category.comp_id, AddMonObj.nsmul_comp,
      (xshFiberBundle_parallelogram Xsh z1).pairing_nsmul_left]
    simp only [Pic.pairing, smul_add, smul_sub, h_frob_at]
    have h0_ν : (0 : (Over.map q_B).obj T_red ⟶ A0) ≫ ν_fib = 0 := AddMonObj.zero_comp ν_fib
    have h_add_ν : ∀ {U : Over (Spec (.of B))} (a b : U ⟶ A0),
        (a + b) ≫ ν_fib = a ≫ ν_fib + b ≫ ν_fib := fun a b ↦ AddMonObj.add_comp a b ν_fib
    simp only [AddMonObj.comp_zero]
    rw [← h_add_ν y₀ w₀, ← Category.assoc Fr (y₀ + w₀) ν_fib,
      ← Category.assoc Fr y₀ ν_fib, ← Category.assoc Fr w₀ ν_fib, ← h0_ν,
      (h_red_pt _).2, (h_red_pt _).2, (h_red_pt _).2, (h_red_pt _).2]
  have h_pair_diag {z' : Spec (.of B) ⟶ Xsh.U_sh.toScheme} {A_B : Over (Spec (.of B))}
      (v : A_B ⟶ xshFiber Xsh z') :
      (xshFiberBundle Xsh z').picClass.pairing v v = 2 • (xshFiberBundle Xsh z').picClass.pull v.left :=
    xsh_pairing_diag Xsh z' v
  let L₀ : Pic A0.left := c₀ - c₁.pull ν_fib.left
  have h2L₀ : 2 • L₀ = 0 := by
    have h_p1 := h_pair_diag (𝟙 A0)
    rw [Over.id_left, Pic.pull_id] at h_p1
    dsimp only [L₀]
    rw [smul_sub, ← h_p1, ← h_pair_diag ν_fib, show c₁.pairing ν_fib ν_fib = c₀.pairing (𝟙 A0) (𝟙 A0) by
      simpa using h_pair_eq (𝟙 A0) (𝟙 A0), sub_self]
  have hL₀_k : L₀.pull (xshFiberMap Xsh hq0).left = 0 := by
    dsimp only [L₀, c₀, c₁]
    rw [map_sub, ← Pic.pull_comp,
      show (xshFiberBundle Xsh (specMap (algebraMap k B) ≫ x1)).picClass.pull (xshFiberMap Xsh hq0).left =
        ((xshFiberBundle Xsh (specMap (algebraMap k B) ≫ x1)).pull
          (xshFiberMap Xsh hq0).left).picClass from (Pic.pull_picClass ..).symm,
      xshFiberBundle_pull Xsh hq0]
    have h_comp_ν : (xshFiberMap Xsh hq0).left ≫ ν_fib.left = (xshFiberMap Xsh hq1).left := by
      have h1 := congrArg Over.Hom.left (h_red_pt (xshFiberMap Xsh hq0)).1
      change (xshFiberMap Xsh hq0).left ≫ ν_fib.left =
        (hbc1.pointEquiv (hbc0.pointEquiv.symm (xshFiberMap Xsh hq0))).left at h1
      rw [h1]
      have h_id : hbc0.pointEquiv.symm (xshFiberMap Xsh hq0) = 𝟙 (xshFiber Xsh x1) :=
        hbc0.pointEquiv.symm_apply_eq.mpr (Over.OverMorphism.ext (Category.id_comp _).symm)
      rw [h_id, IsGroupBaseChange.pointEquiv_apply, Over.comp_left]
      change ((Over.map q_B).map (𝟙 (xshFiber Xsh x1))).left ≫ (xshFiberMap Xsh hq1).left =
        (xshFiberMap Xsh hq1).left
      rw [CategoryTheory.Functor.map_id, Over.id_left, Category.id_comp]
    rw [h_comp_ν,
      show (xshFiberBundle Xsh z1).picClass.pull (xshFiberMap Xsh hq1).left =
        ((xshFiberBundle Xsh z1).pull (xshFiberMap Xsh hq1).left).picClass from
        (Pic.pull_picClass ..).symm,
      xshFiberBundle_pull Xsh hq1, sub_self]
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨δ, hδ2, _, hδ_pair⟩ :=
      exists_twoTorsion_pairing_eq_of_finiteLocal hT Xsh hpic hx (Module.finrank k B) le_rfl π_B L₀ h2L₀ hL₀_k
    exact ⟨δ, hδ2, hδ_pair⟩
  · have hpL₀ : q_pow • L₀ = 0 := by
      let A0_k : Over (Spec (.of k)) := Over.mk (A0.hom ≫ specMap (algebraMap k B))
      let FrA_left : A0.left ⟶ A0.left := xshFrobPow A0.left p (xsh_over_charP A0_k) r₀
      have hFrA_w : FrA_left ≫ A0.hom =
          (A0.hom ≫ specMap (algebraMap k B) ≫
            specMap (xshPowIterRingHom (.of k) p (CharP.cast_eq_zero k p) r₀).hom) ≫ q_B := by
        have hnat := xshFrobPow_naturality (xsh_over_charP A0_k) hB_sp_char A0.hom r₀
        change FrA_left ≫ A0.hom = A0.hom ≫ xshFrobPow (Spec (.of B)) p hB_sp_char r₀ at hnat
        rw [hnat, ← xsh_Spec_map_powIter (.of B) p hB_char r₀, hfrob_B_factor r₀ hr₀_le]
        simp [Category.assoc]
      let f_k : A0.left ⟶ Spec (.of k) := A0.hom ≫ specMap (algebraMap k B) ≫
        specMap (xshPowIterRingHom (.of k) p (CharP.cast_eq_zero k p) r₀).hom
      let FrA : (Over.map q_B).obj (Over.mk f_k) ⟶ A0 := Over.homMk FrA_left hFrA_w
      have hL0_pr : q_pow • c₀ = (c₀.pull FrA_left) :=
        xsh_picClass_pull_frobPow A0_k (Xsh.embeds.isLinearSystem.pull (xshToFamily Xsh _).left) r₀
      have hL1_pr : q_pow • (c₁.pull ν_fib.left) = ((c₁.pull ν_fib.left).pull FrA_left) :=
        xsh_picClass_pull_frobPow A0_k ((Xsh.embeds.isLinearSystem.pull (xshToFamily Xsh z1).left).pull ν_fib.left) r₀
      let u := hbc0.pointEquiv.symm FrA
      have hu0 : FrA_left = u.left ≫ (xshFiberMap Xsh hq0).left := by
        have h_eq := congrArg Over.Hom.left (hbc0.pointEquiv.apply_symm_apply FrA)
        change (hbc0.pointEquiv u).left = FrA_left at h_eq
        rw [IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left] at h_eq
        exact h_eq.symm
      have hu1 : FrA_left ≫ ν_fib.left = u.left ≫ (xshFiberMap Xsh hq1).left := by
        have h1 : FrA_left ≫ ν_fib.left = (hbc1.pointEquiv u).left :=
          congrArg Over.Hom.left (h_red_pt FrA).1
        rw [h1, IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left]
      dsimp only [L₀]; rw [smul_sub, hL0_pr, hL1_pr, ← Pic.pull_comp, hu1, hu0]
      dsimp only [c₀, c₁]
      rw [Pic.pull_comp, Pic.pull_comp,
        show (xshFiberBundle Xsh (specMap (algebraMap k B) ≫ x1)).picClass.pull (xshFiberMap Xsh hq0).left =
          ((xshFiberBundle Xsh (specMap (algebraMap k B) ≫ x1)).pull
            (xshFiberMap Xsh hq0).left).picClass from (Pic.pull_picClass ..).symm,
        xshFiberBundle_pull Xsh hq0,
        show (xshFiberBundle Xsh z1).picClass.pull (xshFiberMap Xsh hq1).left =
          ((xshFiberBundle Xsh z1).pull (xshFiberMap Xsh hq1).left).picClass from
          (Pic.pull_picClass ..).symm,
        xshFiberBundle_pull Xsh hq1, sub_self]
    have hcop : Nat.Coprime 2 q_pow :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2d ↦
        hp2 ((Nat.dvd_prime (Fact.out : p.Prime)).mp
          (Nat.prime_two.dvd_of_dvd_pow h2d) |>.resolve_left (by decide)).symm
    have hL0_zero : L₀ = 0 := (nsmul_eq_zero_iff_of_coprime hcop).mp ⟨h2L₀, hpL₀⟩
    refine ⟨0, by simp, ?_⟩
    change c₀.pairing (SemiCartesianMonoidalCategory.toUnit A0 ≫ 0) (𝟙 A0) = L₀
    rw [hL0_zero]; simp [Pic.pairing, Pic.atPoint]

end Lib.HilbertModularForms.Geometry.Engine
