module

public import Lib.HilbertModularForms.Geometry.Engine.RMHomogFrob
public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Def
import Lib.HilbertModularForms.Geometry.Engine.RMAppTopFiniteLocal
import Lib.HilbertModularForms.Geometry.Engine.RMArtinianLift
import Lib.HilbertModularForms.Geometry.Engine.RMDualNumberRed
import Lib.HilbertModularForms.Geometry.Engine.RMDualNumberRigidity
import Lib.HilbertModularForms.Geometry.Engine.RMLiftSpanning
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.DualNumber
import TauCeti.AlgebraicGeometry.Rigidity.GroupScheme
import TauCeti.RingTheory.TrivSqZeroExt

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open CartesianMonoidalCategory Complex IsLocalRing New.ThetaTori New.Variety.ThetaNull
open scoped MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

theorem rmModuli2_eq_of_dualNumber_hom [IsNoetherianRing O]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (hpic : RMPicSqZeroBound Xsh)
    (A₂ : AbelianScheme (rmModuli2 Xsh)) [IsCommMonObj A₂.toOver]
    (eA : (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver ≅ (rmShiftedAbelianScheme Xsh).toOver)
    (toBase : rmModuli2 Xsh ⟶ Spec (.of O))
    (htoBase : rmModuli2π Xsh ≫ toBase = Xsh.U_sh.ι ≫ Csh.scheme.hom)
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {x₀ : Spec (.of k) ⟶ rmModuli2 Xsh}
    {z₀ z : Spec (.of (TrivSqZeroExt k k)) ⟶ rmModuli2 Xsh}
    (hz₀ : specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀ = z₀)
    (hq₀ : sqZeroReduction k k ≫ z₀ = x₀) (hq : sqZeroReduction k k ≫ z = x₀)
    (h_base : z ≫ toBase = z₀ ≫ toBase)
    (ν : (A₂.baseChange z₀).toOver ⟶ (A₂.baseChange z).toOver) [IsMonHom ν]
    (hν_red :
      (Over.pullback (sqZeroReduction k k)).map ν ≫
        (Over.pullbackComp (sqZeroReduction k k) z).inv.app A₂.toOver ≫
        eqToHom (congrArg (fun u ↦ (Over.pullback u).obj A₂.toOver) hq) =
      (Over.pullbackComp (sqZeroReduction k k) z₀).inv.app A₂.toOver ≫
        eqToHom (congrArg (fun u ↦ (Over.pullback u).obj A₂.toOver) hq₀)) :
    z₀ = z := by
  classical
  obtain ⟨K_comp, _, _, _, ι_k, x₁', hι_inj, hx₁', hx₁'_pi⟩ :=
    rmModuli2_exists_lift_with_spanningCoords hT Xsh x₀
  let x₀' : Spec (.of K_comp) ⟶ rmModuli2 Xsh := specMap ι_k ≫ x₀
  let R₀ := TrivSqZeroExt k k
  let R₁ := TrivSqZeroExt K_comp K_comp
  let j₀ : R₀ →+* R₁ := rmModuli2_tsze_map ι_k
  have hj₀_fst : ∀ x : R₀, (j₀ x).fst = ι_k x.fst := fun x ↦ rmModuli2_tsze_fst _ _
  have hj₀_snd : ∀ x : R₀, (j₀ x).snd = ι_k x.snd := fun x ↦ rmModuli2_tsze_snd _ _
  have hj₀_inj : Function.Injective j₀ := fun a b hab ↦ by
    ext
    · exact hι_inj (by simpa [hj₀_fst] using congrArg TrivSqZeroExt.fst hab)
    · exact hι_inj (by simpa [hj₀_snd] using congrArg TrivSqZeroExt.snd hab)
  let z₀' : Spec (.of R₁) ⟶ rmModuli2 Xsh := specMap j₀ ≫ z₀
  let z' : Spec (.of R₁) ⟶ rmModuli2 Xsh := specMap j₀ ≫ z
  have hz₀' : specMap (algebraMap K_comp R₁) ≫ x₀' = z₀' := by
    dsimp [z₀', x₀', specMap]
    rw [← hz₀, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    dsimp only [R₀, R₁]
    refine congrArg (Spec.map · ≫ x₀) (CommRingCat.hom_ext (RingHom.ext fun c ↦ ?_))
    ext
    · change (algebraMap K_comp (TrivSqZeroExt K_comp K_comp) (ι_k c)).fst =
        (j₀ (algebraMap k (TrivSqZeroExt k k) c)).fst
      rw [hj₀_fst, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.algebraMap_eq_inl,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inl]
    · change (algebraMap K_comp (TrivSqZeroExt K_comp K_comp) (ι_k c)).snd =
        (j₀ (algebraMap k (TrivSqZeroExt k k) c)).snd
      rw [hj₀_snd, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.algebraMap_eq_inl,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inl, map_zero]
  have hq₀' : sqZeroReduction K_comp K_comp ≫ z₀' = x₀' := by
    dsimp [z₀', x₀', sqZeroReduction, specMap]
    rw [← hq₀, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    dsimp only [R₀, R₁]
    refine congrArg (Spec.map · ≫ z₀) (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
    change fstHom K_comp K_comp K_comp (j₀ x) = ι_k (fstHom k k k x)
    exact hj₀_fst x
  have hq' : sqZeroReduction K_comp K_comp ≫ z' = x₀' := by
    dsimp [z', x₀', sqZeroReduction, specMap]
    rw [← hq, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    dsimp only [R₀, R₁]
    refine congrArg (Spec.map · ≫ z) (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
    change fstHom K_comp K_comp K_comp (j₀ x) = ι_k (fstHom k k k x)
    exact hj₀_fst x
  have h_base' : z' ≫ toBase = z₀' ≫ toBase := by
    dsimp [z', z₀']; rw [Category.assoc, Category.assoc, h_base]
  let ν' : (A₂.baseChange z₀').toOver ⟶ (A₂.baseChange z').toOver :=
    (overPbIso A₂.toOver (rfl : specMap j₀ ≫ z₀ = z₀')).inv ≫
      (Over.pullback (specMap j₀)).map ν ≫
      (overPbIso A₂.toOver (rfl : specMap j₀ ≫ z = z')).hom
  have : IsMonHom ν' := by
    let _ : IsLocalRing R₁ := TrivSqZeroExt.isLocalRing
    let _ : FiniteDimensional K_comp R₁ :=
      Module.Finite.equiv (LinearEquiv.symm
        (show TrivSqZeroExt K_comp K_comp ≃ₗ[K_comp] (K_comp × K_comp) from
          { toFun := fun x ↦ (x.fst, x.snd)
            invFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
            left_inv := fun x ↦ by
              ext <;> [exact rmModuli2_tsze_fst x.fst x.snd; exact rmModuli2_tsze_snd x.fst x.snd]
            right_inv := fun p ↦ by
              ext <;> [exact rmModuli2_tsze_fst p.1 p.2; exact rmModuli2_tsze_snd p.1 p.2]
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun c x ↦ by
              ext
              · change (c • x).fst = c * x.fst; rw [TrivSqZeroExt.fst_smul, smul_eq_mul]
              · change (c • x).snd = c * x.snd; rw [TrivSqZeroExt.snd_smul, smul_eq_mul] }))
    let π_R1 : R₁ →ₐ[K_comp] K_comp := TrivSqZeroExt.fstHom K_comp K_comp K_comp
    have hν'_one : η[(A₂.baseChange z₀').toOver] ≫ ν' = η[(A₂.baseChange z').toOver] :=
      abelianScheme_pbIso_conj_one_hom A₂ (specMap j₀)
        (rfl : specMap j₀ ≫ z₀ = z₀') (rfl : specMap j₀ ≫ z = z') ν (IsMonHom.one_hom (f := ν))
    exact isMonHom_of_one_hom_of_flat
      (abelianScheme_isIso_appTop_of_finiteLocal π_R1 (A₂.baseChange z₀')) ν' hν'_one
  obtain ⟨B, _, _, _, _, π_B, ψ_B, z1_B, hψ_B_inj, hq1_B, hz1_B_pi, hqb_B, h_alg_B⟩ :=
    rmModuli2_exists_artinianLocal_lift Xsh (hx₁'_pi : x₁' ≫ rmModuli2π Xsh = x₀') hq'
  let b_B : Spec (.of B) ⟶ Spec (.of R₁) := specMap ψ_B
  let q_B : Spec (.of K_comp) ⟶ Spec (.of B) := specMap π_B.toRingHom
  let z0_B : Spec (.of B) ⟶ Xsh.U_sh.toScheme := specMap (algebraMap K_comp B) ≫ x₁'
  have hq0_B : q_B ≫ z0_B = x₁' := by
    dsimp [q_B, z0_B, specMap]
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h_id : CommRingCat.ofHom (π_B.toRingHom.comp (algebraMap K_comp B)) =
        𝟙 (CommRingCat.of K_comp) :=
      CommRingCat.hom_ext (RingHom.ext fun c ↦ π_B.commutes c)
    change Spec.map (CommRingCat.ofHom (π_B.toRingHom.comp (algebraMap K_comp B))) ≫ x₁' = x₁'
    rw [h_id, Spec.map_id, Category.id_comp]
  have hz0_B_pi : z0_B ≫ rmModuli2π Xsh = b_B ≫ z₀' := by
    dsimp only [z0_B, b_B]
    rw [Category.assoc, hx₁'_pi, ← hz₀', ← Category.assoc]
    change specMap (algebraMap K_comp B) ≫ x₀' =
      (specMap ψ_B ≫ specMap (algebraMap K_comp R₁)) ≫ x₀'
    refine congrArg (· ≫ x₀') ?_
    dsimp only [specMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h_alg_B]
  have h_base_B : z1_B ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom = z0_B ≫ Xsh.U_sh.ι ≫ Csh.scheme.hom := by
    rw [← htoBase, ← Category.assoc, ← Category.assoc, hz1_B_pi, hz0_B_pi]
    simp only [b_B, Category.assoc, h_base']
  let pb0_B := overPbIso A₂.toOver hz0_B_pi.symm
  let pb1_B := overPbIso A₂.toOver hz1_B_pi.symm
  let ν'_B : (A₂.baseChange (z0_B ≫ rmModuli2π Xsh)).toOver ⟶
      (A₂.baseChange (z1_B ≫ rmModuli2π Xsh)).toOver :=
    pb0_B.inv ≫ (Over.pullback b_B).map ν' ≫ pb1_B.hom
  let e0_norm := xshZeroNormIso Xsh A₂ eA z0_B
  let e1_norm := xshZeroNormIso Xsh A₂ eA z1_B
  let ν_X : ((rmShiftedAbelianScheme Xsh).baseChange z0_B).toOver ⟶
      ((rmShiftedAbelianScheme Xsh).baseChange z1_B).toOver :=
    e0_norm.inv ≫ ν'_B ≫ e1_norm.hom
  have hν_X_one : η[((rmShiftedAbelianScheme Xsh).baseChange z0_B).toOver] ≫ ν_X =
      η[((rmShiftedAbelianScheme Xsh).baseChange z1_B).toOver] := by
    have hν'_B_one : η[(A₂.baseChange (z0_B ≫ rmModuli2π Xsh)).toOver] ≫ ν'_B =
        η[(A₂.baseChange (z1_B ≫ rmModuli2π Xsh)).toOver] :=
      abelianScheme_pbIso_conj_one_hom A₂ b_B hz0_B_pi.symm hz1_B_pi.symm ν'
        (IsMonHom.one_hom (f := ν'))
    let e0_inv : ((rmShiftedAbelianScheme Xsh).baseChange z0_B).toOver ⟶
        (A₂.baseChange (z0_B ≫ rmModuli2π Xsh)).toOver := e0_norm.inv
    let e1_hom : (A₂.baseChange (z1_B ≫ rmModuli2π Xsh)).toOver ⟶
        ((rmShiftedAbelianScheme Xsh).baseChange z1_B).toOver := e1_norm.hom
    have h0_norm :
        η[((rmShiftedAbelianScheme Xsh).baseChange z0_B).toOver] ≫ e0_inv =
          η[(A₂.baseChange (z0_B ≫ rmModuli2π Xsh)).toOver] :=
      xshZeroNormIso_one_hom_inv Xsh A₂ eA z0_B
    have h1_norm :
        η[(A₂.baseChange (z1_B ≫ rmModuli2π Xsh)).toOver] ≫ e1_hom =
          η[((rmShiftedAbelianScheme Xsh).baseChange z1_B).toOver] :=
      xshZeroNormIso_one_hom Xsh A₂ eA z1_B
    change η[((rmShiftedAbelianScheme Xsh).baseChange z0_B).toOver] ≫
        (e0_inv ≫ (ν'_B ≫ e1_hom)) =
      η[((rmShiftedAbelianScheme Xsh).baseChange z1_B).toOver]
    rw [← Category.assoc, h0_norm, ← Category.assoc, hν'_B_one, h1_norm]
  have : IsMonHom ν_X :=
    isMonHom_of_one_hom_of_flat
      (abelianScheme_isIso_appTop_of_finiteLocal π_B ((rmShiftedAbelianScheme Xsh).baseChange z0_B))
      ν_X hν_X_one
  have h_j0_sq : sqZeroReduction K_comp K_comp ≫ specMap j₀ = specMap ι_k ≫ sqZeroReduction k k := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
    change fstHom K_comp K_comp K_comp (j₀ x) = ι_k (fstHom k k k x)
    exact hj₀_fst x
  have hν_X_red :
      (Over.pullback q_B).map ν_X ≫
        (Over.pullbackComp q_B z1_B).inv.app Xsh.A_U ≫
        eqToHom (congrArg (fun u ↦ (Over.pullback u).obj Xsh.A_U) hq1_B) =
      (Over.pullbackComp q_B z0_B).inv.app Xsh.A_U ≫
        eqToHom (congrArg (fun u ↦ (Over.pullback u).obj Xsh.A_U) hq0_B) :=
    rmModuli2_dualNumber_red_compat Xsh A₂ eA ι_k j₀ (sqZeroReduction k k)
      (sqZeroReduction K_comp K_comp) q_B b_B x₀ x₀' x₁' rfl hx₁'_pi hq₀ hq rfl rfl
      hq₀' hq' h_j0_sq hqb_B hq0_B hq1_B hz0_B_pi hz1_B_pi ν hν_red
  have h_rig_B := xsh_dualNumber_rigidity_over_artinianLocal hT Xsh hpic π_B hx₁'
    rfl hq0_B hq1_B h_base_B ν_X hν_X_red
  have hz_B_eq : specMap (ψ_B.comp j₀) ≫ z₀ = specMap (ψ_B.comp j₀) ≫ z := by
    calc specMap (ψ_B.comp j₀) ≫ z₀
        = b_B ≫ z₀' := by simp [b_B, z₀', specMap, Category.assoc]
      _ = z0_B ≫ rmModuli2π Xsh := hz0_B_pi.symm
      _ = z1_B ≫ rmModuli2π Xsh := h_rig_B
      _ = b_B ≫ z' := hz1_B_pi
      _ = specMap (ψ_B.comp j₀) ≫ z := by simp [b_B, z', specMap, Category.assoc]
  obtain ⟨_, ⟨W, hW_aff, rfl⟩, hx₀_W, -⟩ :=
    (rmModuli2 Xsh).isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (x₀ (IsLocalRing.closedPoint k))) isOpen_univ
  let hW : IsAffineOpen W := hW_aff
  have h_uniq : ∀ p_r0 : Spec (.of R₀), p_r0 = IsLocalRing.closedPoint R₀ := fun p_r0 ↦ by
    apply PrimeSpectrum.ext
    have h_max (r : PrimeSpectrum R₀) : r.asIdeal = IsLocalRing.maximalIdeal R₀ := by
      have hle : IsLocalRing.maximalIdeal R₀ ≤ r.asIdeal := by
        intro x hx
        have hx_fst : x.fst = 0 := by
          by_contra hne
          have hu : IsUnit x := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (Ne.isUnit hne)
          exact IsLocalRing.maximalIdeal.isMaximal R₀ |>.ne_top
            (Ideal.eq_top_of_isUnit_mem _ hx hu)
        have hx_sq : x ^ 2 = 0 := by
          dsimp only [R₀] at x hx_fst
          ext
          · change (x ^ 2).fst = 0; rw [pow_two, TrivSqZeroExt.fst_mul, hx_fst, mul_zero]
          · change (x ^ 2).snd = 0
            rw [pow_two, TrivSqZeroExt.snd_mul, hx_fst, zero_smul, op_smul_eq_mul, mul_zero,
              add_zero]
        exact r.isPrime.mem_of_pow_mem 2 (hx_sq ▸ r.asIdeal.zero_mem)
      exact ((IsLocalRing.maximalIdeal.isMaximal R₀).eq_of_le r.isPrime.ne_top hle).symm
    exact (h_max p_r0).trans (h_max (IsLocalRing.closedPoint R₀)).symm
  have h_pt_R0 (w : Spec (.of R₀) ⟶ rmModuli2 Xsh) (hw : sqZeroReduction k k ≫ w = x₀) :
      LandsIn w W := fun p_r0 _ ↦ by
    have h_pt_eq : w p_r0 = x₀ (IsLocalRing.closedPoint k) := by
      rw [h_uniq p_r0, ← h_uniq ((sqZeroReduction k k) (IsLocalRing.closedPoint k)), ← hw]
      rfl
    exact show w p_r0 ∈ (W : Set _) from h_pt_eq ▸ hx₀_W
  obtain ⟨α₀, hα₀⟩ := landsIn_opensRange.mp (hW.opensRange_fromSpec ▸ h_pt_R0 z₀ hq₀)
  obtain ⟨α, hα⟩ := landsIn_opensRange.mp (hW.opensRange_fromSpec ▸ h_pt_R0 z hq)
  rw [← hα₀, ← hα, ← Category.assoc, ← Category.assoc] at hz_B_eq
  have h_spec_eq := (cancel_mono hW.fromSpec).mp hz_B_eq
  rw [← Spec.map_comp, ← Spec.map_comp] at h_spec_eq
  have h_ring_eq := Spec.map_inj.mp h_spec_eq
  have h_inj_tot : Function.Injective (ψ_B.comp j₀) := hψ_B_inj.comp hj₀_inj
  have h_α_eq : α₀ = α := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun s ↦ ?_
    exact h_inj_tot (ConcreteCategory.congr_hom h_ring_eq s)
  rw [← hα₀, ← hα, h_α_eq]


end Lib.HilbertModularForms.Geometry.Engine
