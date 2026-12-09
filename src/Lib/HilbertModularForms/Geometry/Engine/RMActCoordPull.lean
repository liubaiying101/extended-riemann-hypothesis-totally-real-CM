module

public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Def
import Lib.HilbertModularForms.Geometry.Engine.RMFiberMap
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Dense
import Lib.HilbertModularForms.Geometry.Engine.RMShiftedRiemannAux
import Lib.HilbertModularForms.Geometry.Engine.RMTwoTorsionEtale
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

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

lemma rmShiftedAct_levelCoordBundle_pull [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) :
    (levelCoordBundle Csh ω).pull (rmShiftedAct Xsh ≫ Xsh.U_sh.ι) =
      Xsh.N_U.pull (SemiCartesianMonoidalCategory.toUnit (rmShiftedTwoTorsion Xsh).toOver ≫
        Xsh.σ ω + rmShiftedTwoTorsionι Xsh).left := by
  obtain ⟨hred, I, pts, hpts_dense, hpts_over⟩ := rmTP_shiftedTwoTorsion_isReduced_and_dense Xsh
  let h_sep_G : IsSeparatingFamily pts := ⟨hred, hpts_dense⟩
  let L := Xsh.N_U.pull (rmShiftedAct Xsh ≫ (Xsh.σ ω).left)
  let M := Xsh.N_U.pull (SemiCartesianMonoidalCategory.toUnit (rmShiftedTwoTorsion Xsh).toOver ≫
    Xsh.σ ω + rmShiftedTwoTorsionι Xsh).left
  have hL_eq : (levelCoordBundle Csh ω).pull (rmShiftedAct Xsh ≫ Xsh.U_sh.ι) = L := by
    rw [LineBundle.pull_comp, ← Xsh.σ_pull ω, ← LineBundle.pull_comp]
  rw [hL_eq]
  have hL_lin : L.IsLinearSystem := Xsh.embeds.isLinearSystem.pull _
  have hM_lin : M.IsLinearSystem := Xsh.embeds.isLinearSystem.pull _
  refine (hL_lin.ext_of_transition_eq_mul hM_lin fun i_L j_M k A t hi hj ↦ ?_).symm
  refine h_sep_G.pointFn_ext ((hM_lin.isRegularOn_transition j_M k).mono (inf_le_right (a := L.opens i_L)))
    (((hM_lin.isRegularOn_transition j_M i_L).mul (hL_lin.isRegularOn_transition i_L k)).mono
      (le_inf inf_le_right inf_le_left))
    ?_ A t (landsIn_inf.2 ⟨hi, hj⟩)
  intro c hc
  obtain ⟨hL_in, hM_in⟩ := landsIn_inf.1 hc
  obtain ⟨p, hp⟩ := hpts_over c
  let gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU p)
  let yT : (Over.map (Xsh.ηU p)).obj (𝟙_ (Over (Spec (.of ℂ)))) ⟶ (rmShiftedTwoTorsion Xsh).toOver :=
    Over.homMk (pts c) hp
  let yA : (Over.map (Xsh.ηU p)).obj (𝟙_ (Over (Spec (.of ℂ)))) ⟶ Xsh.A_U :=
    yT ≫ rmShiftedTwoTorsionι Xsh
  obtain ⟨v, hv⟩ := (Xsh.u p).surjective (gbc.pointEquiv.symm yA)
  have h2yA : (2 : ℕ) • yA = 0 := by
    dsimp [yA]; rw [← comp_nsmul, rmShiftedTwoTorsionι_two_smul Xsh, AddMonObj.comp_zero]
  have h2v : (2 : ℕ) • v ∈ rmLattice P p.1 := by
    rw [← Xsh.u_lattice p, (Xsh.u p).eq_zero_iff, map_nsmul]
    apply gbc.pointEquiv.injective
    rw [map_nsmul, LinearEquiv.map_zero, hv, gbc.pointEquiv.apply_symm_apply, h2yA]
  obtain ⟨δ', hl⟩ := exists_rmTwoTorsionLift_sub_mem P p.1 h2v
  have hexp_δ' : (Xsh.u p).expMap (rmTwoTorsionLift P p.1 δ') = (Xsh.u p).expMap v := by
    rw [eq_comm, ← sub_eq_zero, ← map_sub]
    exact ((Xsh.u p).eq_zero_iff _).1 ((Xsh.u_lattice p).symm ▸ hl)
  have h_pt_eq : gbc.pointEquiv ((Xsh.u p).expMap (rmTwoTorsionLift P p.1 δ')) =
      Over.homMk (pts c ≫ (rmShiftedTwoTorsionι Xsh).left) (by rw [Category.assoc, Over.w]; exact hp) := by
    rw [hexp_δ', hv, gbc.pointEquiv.apply_symm_apply]; exact Over.OverMorphism.ext rfl
  have h_act_c : pts c ≫ rmShiftedAct Xsh = Xsh.ηU (p.1, p.2 + δ') :=
    (exists_rmShiftedTwoTorsion_equivRel Xsh).choose_spec.2.2.2.2 p δ' (pts c) hp h_pt_eq
  let M_idx := r ^ i * (r * r * n)
  let zω := rmLevelLift P e M_idx p.1 ω
  have hM_pt : (pts c ≫ (SemiCartesianMonoidalCategory.toUnit (rmShiftedTwoTorsion Xsh).toOver ≫
        Xsh.σ ω + rmShiftedTwoTorsionι Xsh).left) =
      (xshExpPoint Xsh p (zω + rmTwoTorsionLift P p.1 δ')).left := by
    have h1 : yT ≫ SemiCartesianMonoidalCategory.toUnit (rmShiftedTwoTorsion Xsh).toOver ≫ Xsh.σ ω =
        SemiCartesianMonoidalCategory.toUnit ((Over.map (Xsh.ηU p)).obj (𝟙_ _)) ≫ Xsh.σ ω := by
      rw [← Category.assoc]
      congr 1; apply Over.OverMorphism.ext; simp
    have h2 : yT ≫ (SemiCartesianMonoidalCategory.toUnit (rmShiftedTwoTorsion Xsh).toOver ≫
          Xsh.σ ω + rmShiftedTwoTorsionι Xsh) =
        xshExpPoint Xsh p (zω + rmTwoTorsionLift P p.1 δ') := by
      rw [comp_add, h1]
      change SemiCartesianMonoidalCategory.toUnit ((Over.map (Xsh.ηU p)).obj (𝟙_ _)) ≫ Xsh.σ ω + yA =
        gbc.pointEquiv ((Xsh.u p).expMap (zω + rmTwoTorsionLift P p.1 δ'))
      have h_σp : SemiCartesianMonoidalCategory.toUnit ((Over.map (Xsh.ηU p)).obj (𝟙_ _)) ≫ Xsh.σ ω =
          gbc.pointEquiv ((Xsh.u p).expMap zω) := Xsh.σ_at ω p
      have hyA_eq : gbc.pointEquiv ((Xsh.u p).expMap (rmTwoTorsionLift P p.1 δ')) = yA :=
        h_pt_eq.trans (Over.OverMorphism.ext rfl)
      rw [h_σp, ← hyA_eq, ← map_add, ← map_add]
    exact congrArg Over.Hom.left h2
  have hL_pt : (pts c ≫ rmShiftedAct Xsh ≫ (Xsh.σ ω).left) =
      (xshExpPoint Xsh (p.1, p.2 + δ') zω).left := by
    rw [← Category.assoc, h_act_c]
    have h2 : (SemiCartesianMonoidalCategory.toUnit (Over.mk (Xsh.ηU (p.1, p.2 + δ'))) ≫
          Xsh.σ ω).left =
        (xshExpPoint Xsh (p.1, p.2 + δ') zω).left :=
      congrArg Over.Hom.left (Xsh.σ_at ω (p.1, p.2 + δ'))
    exact h2
  let v_M (s : RMLevelIndex P e (r * r * n)) : ℂ :=
    rmShiftedThetaCoord P e n r p.1 p.2 s (zω + rmTwoTorsionLift P p.1 δ')
  let v_L (s : RMLevelIndex P e (r * r * n)) : ℂ :=
    rmShiftedThetaCoord P e n r p.1 (p.2 + δ') s zω
  have h_vM : M.IsHomogeneousCoords (pts c) v_M := by
    dsimp [M]; rw [IsHomogeneousCoords.pull_iff, hM_pt]
    exact xshExpPoint_isHomogeneousCoords Xsh p (zω + rmTwoTorsionLift P p.1 δ')
  have h_vL : L.IsHomogeneousCoords (pts c) v_L := by
    dsimp [L]; rw [IsHomogeneousCoords.pull_iff, hL_pt]
    exact xshExpPoint_isHomogeneousCoords Xsh (p.1, p.2 + δ') zω
  let B_f := rmAutomorphyForm e (r * r * n) p.1
  let l' := rmTwoTorsionLift P p.1 p.2 + rmTwoTorsionLift P p.1 δ' -
    rmTwoTorsionLift P p.1 (p.2 + δ')
  have hl' : l' ∈ rmLattice P p.1 := rmTwoTorsionLift_add_sub_mem P p.1 p.2 δ'
  let u₀ : ℂ := rmMultiplier e (r * r * n) p.1 l' *
    Complex.exp (-B_f (rmTwoTorsionLift P p.1 p.2) (zω + rmTwoTorsionLift P p.1 δ') +
      B_f (rmTwoTorsionLift P p.1 (p.2 + δ')) zω +
      B_f l' (zω + rmTwoTorsionLift P p.1 (p.2 + δ')) + B_f l' l' / 2)
  have hu₀ : IsUnit u₀ :=
    (mul_ne_zero (by simp [rmMultiplier]) (Complex.exp_ne_zero _)).isUnit
  have hv_eq (s : RMLevelIndex P e (r * r * n)) : v_M s = u₀ * v_L s := by
    dsimp [v_M, v_L, rmShiftedThetaCoord]
    have h_add := New.apply_add_of_mem_thetaSpace
      (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr p.1 s) hl'
      (zω + rmTwoTorsionLift P p.1 (p.2 + δ'))
    rw [show zω + rmTwoTorsionLift P p.1 δ' + rmTwoTorsionLift P p.1 p.2 =
        zω + rmTwoTorsionLift P p.1 (p.2 + δ') + l' by dsimp [l']; abel, h_add]
    have h_exp : Complex.exp (B_f (rmTwoTorsionLift P p.1 (p.2 + δ')) zω) *
        Complex.exp (-B_f (rmTwoTorsionLift P p.1 (p.2 + δ')) zω) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    dsimp only [u₀]
    simp only [Complex.exp_add]
    trans rmMultiplier e (r * r * n) p.1 l' *
        (Complex.exp (-(B_f (rmTwoTorsionLift P p.1 p.2)) (zω + rmTwoTorsionLift P p.1 δ')) *
          (Complex.exp ((B_f (rmTwoTorsionLift P p.1 (p.2 + δ'))) zω) *
            Complex.exp (-B_f (rmTwoTorsionLift P p.1 (p.2 + δ')) zω)) *
          Complex.exp ((B_f l') (zω + rmTwoTorsionLift P p.1 (p.2 + δ'))) *
          Complex.exp ((B_f l') l' / 2)) *
        rmLevelThetaCoord P e n r p.1 s (zω + rmTwoTorsionLift P p.1 (p.2 + δ'))
    · rw [h_exp, mul_one]; dsimp [B_f]; ring
    · dsimp [B_f]; ring
  have hi_L : IsUnit (v_L i_L) := (h_vL.landsIn_iff_isUnit i_L).1 hL_in
  have hi_M : IsUnit (v_M i_L) := by rw [hv_eq]; exact hu₀.mul hi_L
  have hj_M : IsUnit (v_M j_M) := (h_vM.landsIn_iff_isUnit j_M).1 hM_in
  simp only [Pi.mul_apply, h_vM.transition_eq_mul_inverse hj_M,
    h_vL.transition_eq_mul_inverse hi_L, Ring.inverse_eq_inv]
  rw [hv_eq k, hv_eq i_L, hv_eq j_M]
  have hL_ne : v_L i_L ≠ 0 := hi_L.ne_zero
  have hM_ne : v_L j_M ≠ 0 := fun h0 ↦ by rw [hv_eq j_M, h0, mul_zero] at hj_M; exact hj_M.ne_zero rfl
  field_simp [hu₀.ne_zero, hL_ne, hM_ne]

/-! ### Char-2 square-zero Picard helpers and tower induction over Artinian local algebras -/

omit [NumberField F] [IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] in
noncomputable def ringHomLiftOfSurj {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (φ : R →+* S) (hφ : Function.Surjective φ) (g : R →+* T)
    (hker : RingHom.ker φ ≤ RingHom.ker g) : S →+* T :=
  (Ideal.Quotient.lift (RingHom.ker φ) g (fun _ ha ↦ hker ha)).comp
    (RingHom.quotientKerEquivOfSurjective hφ).symm.toRingHom

omit [NumberField F] [IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] in
lemma ringHomLiftOfSurj_comp_apply {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (φ : R →+* S) (hφ : Function.Surjective φ) (g : R →+* T)
    (hker : RingHom.ker φ ≤ RingHom.ker g) (x : R) :
    ringHomLiftOfSurj φ hφ g hker (φ x) = g x := by
  dsimp only [ringHomLiftOfSurj, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  have h : (RingHom.quotientKerEquivOfSurjective hφ).symm (φ x) =
      Ideal.Quotient.mk (RingHom.ker φ) x :=
    (RingHom.quotientKerEquivOfSurjective hφ).symm_apply_eq.mpr rfl
  rw [h]
  exact Ideal.Quotient.lift_mk (RingHom.ker φ) g (fun _ ha ↦ hker ha)

omit [NumberField F] [IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] in
lemma sqZero_quotient_ideal_map_mul_eq_zero {B C : Type} [CommRing B] [CommRing C]
    (r_B : B →+* C) {I : Ideal B} (hI_sq : ∀ a b : B, a ∈ I → b ∈ I → a * b = 0) :
    ∀ x y : C, x ∈ Ideal.map r_B I → y ∈ Ideal.map r_B I → x * y = 0 := by
  intro x y hx hy
  change x ∈ Submodule.span C (r_B '' (I : Set B)) at hx
  change y ∈ Submodule.span C (r_B '' (I : Set B)) at hy
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, ha, rfl⟩ := hu
    induction hy using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b, hb, rfl⟩ := hv
      rw [← map_mul, hI_sq a b ha hb, map_zero]
    | zero => simp
    | add v₁ v₂ _ _ h₁ h₂ => rw [mul_add, h₁, h₂, add_zero]
    | smul c v _ hv => rw [mul_smul_comm, hv, smul_zero]
  | zero => simp
  | add u₁ u₂ _ _ h₁ h₂ => rw [add_mul, h₁, h₂, add_zero]
  | smul c u _ hu => rw [smul_mul_assoc, hu, smul_zero]

omit [NumberField F] [IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] in
lemma ideal_map_mul_eq_zero_of_mul_eq_zero {B C : Type} [CommRing B] [CommRing C]
    (r_B : B →+* C) {I J : Ideal B} (hIJ : ∀ x ∈ I, ∀ y ∈ J, x * y = 0) :
    ∀ x ∈ Ideal.map r_B I, ∀ y ∈ Ideal.map r_B J, x * y = 0 := by
  intro x hx y hy
  change x ∈ Submodule.span C (r_B '' (I : Set B)) at hx
  change y ∈ Submodule.span C (r_B '' (J : Set B)) at hy
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, ha, rfl⟩ := hu
    induction hy using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b, hb, rfl⟩ := hv
      rw [← map_mul, hIJ a ha b hb, map_zero]
    | zero => simp
    | add v₁ v₂ _ _ h₁ h₂ => rw [mul_add, h₁, h₂, add_zero]
    | smul c v _ hv => rw [mul_smul_comm, hv, smul_zero]
  | zero => simp
  | add u₁ u₂ _ _ h₁ h₂ => rw [add_mul, h₁, h₂, add_zero]
  | smul c u _ hu => rw [smul_mul_assoc, hu, smul_zero]

noncomputable def sqZeroPullbackLift
    {B B' : Type} [CommRing B] [CommRing B'] (φ : B →+* B') (hφ_surj : Function.Surjective φ)
    {A_B : Over (Spec (.of B))} {C : CommRingCat} (t : Spec C ⟶ A_B.left) :
    Spec (.of (C ⧸ Ideal.map (Spec.preimage (t ≫ A_B.hom)).hom (RingHom.ker φ))) ⟶
      ((Over.pullback (specMap φ)).obj A_B).left :=
  let r_B := Spec.preimage (t ≫ A_B.hom)
  let I_t := Ideal.map r_B.hom (RingHom.ker φ)
  let q_t : C →+* C ⧸ I_t := Ideal.Quotient.mk I_t
  let hker : RingHom.ker φ ≤ RingHom.ker (q_t.comp r_B.hom) := fun _ hx ↦ by
    simp only [RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply, q_t,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ hx
  let ρ_t : B' →+* C ⧸ I_t :=
    ringHomLiftOfSurj φ hφ_surj (q_t.comp r_B.hom) hker
  pullback.lift (Spec.map (CommRingCat.ofHom q_t) ≫ t) (specMap ρ_t) <| by
    rw [Category.assoc]
    have h_tA : t ≫ A_B.hom = Spec.map r_B := (Spec.map_preimage (t ≫ A_B.hom)).symm
    conv_lhs => rhs; rw [h_tA]
    dsimp only [specMap]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext b
    exact (ringHomLiftOfSurj_comp_apply φ hφ_surj (q_t.comp r_B.hom) hker b).symm

omit [NumberField F] [IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] in
lemma sqZeroPullbackLift_fst
    {B B' : Type} [CommRing B] [CommRing B'] (φ : B →+* B') (hφ_surj : Function.Surjective φ)
    {A_B : Over (Spec (.of B))} {C : CommRingCat} (t : Spec C ⟶ A_B.left) :
    sqZeroPullbackLift φ hφ_surj t ≫ pullback.fst A_B.hom (specMap φ) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.map (Spec.preimage (t ≫ A_B.hom)).hom (RingHom.ker φ)))) ≫ t :=
  pullback.lift_fst _ _ _

omit [NumberField F] [IsTotallyReal F] [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] in
lemma sqZeroPullbackLift_comp
    {B B' : Type} [CommRing B] [CommRing B'] (φ : B →+* B') (hφ_surj : Function.Surjective φ)
    {A_B : Over (Spec (.of B))} {C D : CommRingCat} (ψ : C ⟶ D) (t : Spec C ⟶ A_B.left) :
    let I_C := Ideal.map (Spec.preimage (t ≫ A_B.hom)).hom (RingHom.ker φ)
    let I_D := Ideal.map (Spec.preimage ((Spec.map ψ ≫ t) ≫ A_B.hom)).hom (RingHom.ker φ)
    let h_le : I_C ≤ I_D.comap ψ.hom := by
      intro x hx
      have hr : (Spec.preimage ((Spec.map ψ ≫ t) ≫ A_B.hom)).hom =
          ψ.hom.comp (Spec.preimage (t ≫ A_B.hom)).hom := by
        rw [Category.assoc, Spec.preimage_comp, Spec.preimage_map]; rfl
      rw [Ideal.mem_comap]
      change ψ.hom x ∈ Ideal.map (Spec.preimage ((Spec.map ψ ≫ t) ≫ A_B.hom)).hom (RingHom.ker φ)
      rw [hr, ← Ideal.map_map]
      exact Ideal.mem_map_of_mem ψ.hom hx
    Spec.map (CommRingCat.ofHom (Ideal.quotientMap I_D ψ.hom h_le)) ≫
        sqZeroPullbackLift φ hφ_surj t =
      sqZeroPullbackLift φ hφ_surj (Spec.map ψ ≫ t) := by
  intro I_C I_D h_le
  apply pullback.hom_ext
  · rw [Category.assoc, sqZeroPullbackLift_fst, sqZeroPullbackLift_fst,
      ← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
    congr 2
  · simp only [sqZeroPullbackLift, Category.assoc, pullback.lift_snd]
    dsimp only [specMap]
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b'
    obtain ⟨b, rfl⟩ := hφ_surj b'
    have hkerC : RingHom.ker φ ≤ RingHom.ker ((Ideal.Quotient.mk I_C).comp
        (Spec.preimage (t ≫ A_B.hom)).hom) := fun _ hx ↦ by
      simp only [RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hx
    have hkerD : RingHom.ker φ ≤ RingHom.ker ((Ideal.Quotient.mk I_D).comp
        (Spec.preimage ((Spec.map ψ ≫ t) ≫ A_B.hom)).hom) := fun _ hx ↦ by
      simp only [RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hx
    change Ideal.quotientMap I_D ψ.hom h_le
        (ringHomLiftOfSurj φ hφ_surj ((Ideal.Quotient.mk I_C).comp
          (Spec.preimage (t ≫ A_B.hom)).hom) hkerC (φ b)) =
      ringHomLiftOfSurj φ hφ_surj ((Ideal.Quotient.mk I_D).comp
        (Spec.preimage ((Spec.map ψ ≫ t) ≫ A_B.hom)).hom) hkerD (φ b)
    rw [ringHomLiftOfSurj_comp_apply φ hφ_surj _ hkerC b,
      ringHomLiftOfSurj_comp_apply φ hφ_surj _ hkerD b]
    change Ideal.quotientMap I_D ψ.hom h_le (Ideal.Quotient.mk I_C
        ((Spec.preimage (t ≫ A_B.hom)).hom b)) =
      Ideal.Quotient.mk I_D ((Spec.preimage ((Spec.map ψ ≫ t) ≫ A_B.hom)).hom b)
    rw [Ideal.quotientMap_mk, Category.assoc, Spec.preimage_comp, Spec.preimage_map]
    rfl


end Lib.HilbertModularForms.Geometry.Engine
