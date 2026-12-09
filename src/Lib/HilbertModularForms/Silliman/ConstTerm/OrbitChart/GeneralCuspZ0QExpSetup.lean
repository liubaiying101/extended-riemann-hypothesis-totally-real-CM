module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.BaseChangeCuspPoint
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspChoice
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspZ0QExpAnalytic
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspZ0QExpBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrQExpHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.PiProductAffineHolomorphic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Affine Chart, Surjective Tensor Cover, and Joint Analytic Witness on `Z0JoinGlob`

Constructs `Z0QExpSetup U 𝔫 q ch` bundling:
1. Affine charts `V₁ ⊆ orbitBaseScheme`, `V₂ ⊆ (M.C0_aug c_q).scheme.left`, and `W₀ ⊆ Z0`.
2. Basic-open denominator `r_K1 ∈ Γ(U_K1, ch.W_K1)` and joint complex witness `τ_wit ∈ ℍ^F`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section Z0QExpSetup

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

omit [IsTotallyReal F] in
/-- Unit fractional ideal `A ⊔ B` containing both `A` and `B`. -/
def fracIdealSup (A B : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 ((A : FractionalIdeal (𝓞 F)⁰ F) ⊔ B) fun h0 ↦
    A.ne_zero (le_antisymm (le_trans le_sup_left h0.le) bot_le)

omit [IsTotallyReal F] in
lemma left_le_fracIdealSup (A B : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (A : FractionalIdeal (𝓞 F)⁰ F) ≤ fracIdealSup A B := le_sup_left

omit [IsTotallyReal F] in
lemma right_le_fracIdealSup (A B : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (B : FractionalIdeal (𝓞 F)⁰ F) ≤ fracIdealSup A B := le_sup_right

/-- Ambient fractional ideal `cp_q.M_big ⊔ rmAugQLattice(c_q)` for `Z0JoinGlob`. -/
def z0AmbLat {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  fracIdealSup ch.cp_q.M_big (rmAugQLattice (P.t ch.c_q) (U.G.he ch.c_q) odd_one (U.G.hr ch.c_q))

/-- 2-factor `Over` family `(orbitBaseClosure, M.C0_aug c_q)` indexed by `Bool`. -/
@[reducible] def z0BoolTarget (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) : Bool → Over (Spec (.of M.OGlob))
  | false => (orbitBaseClosure M 𝔫 c₀).scheme
  | true => (M.C0_aug c_q).scheme

/-- Diagonal `Over`-morphism `Z0JoinGlob ⟶ ∏ᶜ (z0BoolTarget ...)`. -/
def joinToBool (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme ⟶ ∏ᶜ (z0BoolTarget M 𝔫 c₀ c_q) :=
  Pi.lift fun b ↦ match b with
    | false => joinToBase M 𝔫 c₀ c_q g_q
    | true => joinToC0 M 𝔫 c₀ c_q g_q

lemma isClosedImmersion_joinToBool (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) (g_q : GL (Fin 2) F) :
    IsClosedImmersion (joinToBool M 𝔫 c₀ c_q g_q).left := by
  let f₀ := (z0BoolTarget M 𝔫 c₀ c_q false).hom
  let f₁ := (z0BoolTarget M 𝔫 c₀ c_q true).hom
  let PB : Over (Spec (.of M.OGlob)) := Over.mk (pullback.fst f₀ f₁ ≫ f₀)
  let e_hom : PB ⟶ ∏ᶜ (z0BoolTarget M 𝔫 c₀ c_q) :=
    Pi.lift fun b ↦ match b with
      | false => (Over.homMk (pullback.fst f₀ f₁) rfl : PB ⟶ z0BoolTarget M 𝔫 c₀ c_q false)
      | true => (Over.homMk (pullback.snd f₀ f₁)
          pullback.condition.symm : PB ⟶ z0BoolTarget M 𝔫 c₀ c_q true)
  let e_inv : ∏ᶜ (z0BoolTarget M 𝔫 c₀ c_q) ⟶ PB :=
    Over.homMk (pullback.lift
      (Pi.π (z0BoolTarget M 𝔫 c₀ c_q) false).left
      (Pi.π (z0BoolTarget M 𝔫 c₀ c_q) true).left
      ((Over.w (Pi.π (z0BoolTarget M 𝔫 c₀ c_q) false)).trans
        (Over.w (Pi.π (z0BoolTarget M 𝔫 c₀ c_q) true)).symm)) (by
        change pullback.lift _ _ _ ≫ pullback.fst f₀ f₁ ≫ f₀ = _
        rw [← Category.assoc, pullback.lift_fst]
        exact Over.w (Pi.π (z0BoolTarget M 𝔫 c₀ c_q) false))
  have h_hi : e_hom ≫ e_inv = 𝟙 PB := by
    apply Over.OverMorphism.ext; apply pullback.hom_ext
    · rw [Over.comp_left, Over.id_left, Category.assoc]
      change e_hom.left ≫ (pullback.lift _ _ _ ≫ pullback.fst f₀ f₁) = _
      rw [pullback.lift_fst, ← Over.comp_left]
      dsimp only [e_hom]; erw [limit.lift_π]; exact (Category.id_comp _).symm
    · rw [Over.comp_left, Over.id_left, Category.assoc]
      change e_hom.left ≫ (pullback.lift _ _ _ ≫ pullback.snd f₀ f₁) = _
      rw [pullback.lift_snd, ← Over.comp_left]
      dsimp only [e_hom]; erw [limit.lift_π]; exact (Category.id_comp _).symm
  have h_ih : e_inv ≫ e_hom = 𝟙 (∏ᶜ (z0BoolTarget M 𝔫 c₀ c_q)) := by
    apply Pi.hom_ext; intro b; apply Over.OverMorphism.ext
    cases b
    · rw [Category.assoc]
      dsimp only [e_hom]; erw [limit.lift_π]; rw [Category.id_comp, Over.comp_left]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc]
      dsimp only [e_hom]; erw [limit.lift_π]; rw [Category.id_comp, Over.comp_left]
      exact pullback.lift_snd _ _ _
  have _ : IsIso e_hom.left :=
    ⟨⟨e_inv.left, congrArg Over.Hom.left h_hi, congrArg Over.Hom.left h_ih⟩⟩
  have hfac : joinToProd M 𝔫 c₀ c_q g_q ≫ e_hom.left = (joinToBool M 𝔫 c₀ c_q g_q).left := by
    let j_over : (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme ⟶ PB :=
      Over.homMk (joinToProd M 𝔫 c₀ c_q g_q) (by
        change joinToProd M 𝔫 c₀ c_q g_q ≫ pullback.fst f₀ f₁ ≫ f₀ = _
        rw [← Category.assoc, joinToProd, pullback.lift_fst, Over.w])
    have h_over : j_over ≫ e_hom = joinToBool M 𝔫 c₀ c_q g_q := by
      apply Pi.hom_ext; intro b; apply Over.OverMorphism.ext
      cases b
      · rw [Category.assoc]
        change (j_over ≫ (e_hom ≫ Pi.π _ false)).left = (joinToBool M 𝔫 c₀ c_q g_q ≫ Pi.π _ false).left
        dsimp only [e_hom, joinToBool]; erw [limit.lift_π, limit.lift_π]; rw [Over.comp_left]
        exact pullback.lift_fst _ _ _
      · rw [Category.assoc]
        change (j_over ≫ (e_hom ≫ Pi.π _ true)).left = (joinToBool M 𝔫 c₀ c_q g_q ≫ Pi.π _ true).left
        dsimp only [e_hom, joinToBool]; erw [limit.lift_π, limit.lift_π]; rw [Over.comp_left]
        exact pullback.lift_snd _ _ _
    exact congrArg Over.Hom.left h_over
  rw [← hfac]
  have _ : IsClosedImmersion (joinToProd M 𝔫 c₀ c_q g_q) := isClosedImmersion_joinToProd M 𝔫 c₀ c_q g_q
  exact IsClosedImmersion.comp (joinToProd M 𝔫 c₀ c_q g_q) e_hom.left

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] in
private lemma map_genericPoint_of_isDominant {X Y : Scheme.{0}}
    [IrreducibleSpace X] [IrreducibleSpace Y] [T0Space Y] (f : X ⟶ Y) [IsDominant f] :
    f (genericPoint X) = genericPoint Y := by
  refine IsGenericPoint.eq (Set.eq_univ_iff_forall.mpr fun y ↦ ?_)
    ((IrreducibleSpace.isIrreducible_univ Y).isGenericPoint_genericPoint isClosed_univ)
  rw [← closure_closure (s := {f (genericPoint X)})]
  exact closure_mono (Set.range_subset_iff.mpr fun x ↦
    (genericPoint_specializes x).map f.continuous |>.mem_closed isClosed_closure (subset_closure rfl))
    ((IsDominant.denseRange (f := f)).closure_range.symm ▸ Set.mem_univ y)

/-- Bundled setup for `z0Join_qExpO`. -/
structure Z0QExpSetup (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (q : Quotient (cuspDiaSetoid p 𝔫)) (ch : GeneralCuspLiftChoice U 𝔫 q) where
  V₁ : (orbitBaseScheme U.G 𝔫 ch.c₀).Opens
  hV₁_aff : IsAffineOpen V₁
  hgenV₁ : letI := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
    genericPoint (orbitBaseScheme U.G 𝔫 ch.c₀) ∈ V₁
  V₂ : (U.G.C0_aug ch.c_q).scheme.left.Opens
  hV₂_aff : IsAffineOpen V₂
  hV₂_eq : V₂ = (rmAugC0Bundle (U.G.C0_aug ch.c_q)).opens (Sum.inl 0)
  hV₂_ne : Nonempty V₂
  ζ_T : (U.G.OGlob)ˣ
  hζ_T : U.G.ιO ζ_T = (zetaLevelComplex (P.t ch.c_q) (U.G.e ch.c_q) 1 (U.G.r ch.c_q) : ℂ)
  W₀ : (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left.Opens
  hW₀_aff : IsAffineOpen W₀
  hW₀_eq : W₀ = (joinToBool U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left ⁻¹ᵁ
    Finset.univ.inf fun b : Bool ↦ (Pi.π (z0BoolTarget U.G 𝔫 ch.c₀ ch.c_q) b).left ⁻¹ᵁ
      (match b with | false => V₁ | true => V₂)
  hW₀_le₁ : W₀ ≤ (joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left ⁻¹ᵁ V₁
  hW₀_le₂ : W₀ ≤ (joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left ⁻¹ᵁ V₂
  hgenW₀ : letI := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    genericPoint (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left ∈ W₀
  r_K1 : Γ(orbitK1Scheme U.G 𝔫 ch.c₀ (muLine P 𝔫), ch.td_q.qd.ch.W_K1)
  hW_K1'_le_W : (orbitK1Scheme U.G 𝔫 ch.c₀ (muLine P 𝔫)).basicOpen r_K1 ≤ ch.td_q.qd.ch.W_K1
  hW_K1'_le_V₁ : (orbitK1Scheme U.G 𝔫 ch.c₀ (muLine P 𝔫)).basicOpen r_K1 ≤
    (orbitK1ToBase U.G 𝔫 ch.c₀ (muLine P 𝔫)).left ⁻¹ᵁ V₁
  hgen_K1' : letI := isIntegral_orbitK1Scheme U.G 𝔫 ch.c₀ (muLine P 𝔫)
    genericPoint (orbitK1Scheme U.G 𝔫 ch.c₀ (muLine P 𝔫)) ∈
      (orbitK1Scheme U.G 𝔫 ch.c₀ (muLine P 𝔫)).basicOpen r_K1
  hr_K1_ne : r_K1 ≠ 0
  τ_wit : HilbertHalfSpace F
  hτ_wit_Z0 : ∀ᶠ z in 𝓝 (fun w ↦ (τ_wit w : ℂ)),
    LandsIn ((Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left W₀
  hτ_wit_K1 : LandsIn ((orbitK1Closure U.G 𝔫 ch.c₀ (muLine P 𝔫)).point (ch.g_q • τ_wit)).left
    ((orbitK1Scheme U.G 𝔫 ch.c₀ (muLine P 𝔫)).basicOpen r_K1)

lemma exists_joint_τ_wit (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_q : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg : g_q ∈ GL2Plus F)
    (W₀ : (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.left.Opens)
    (hW₀_ne : Nonempty W₀)
    (W_K1' : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).Opens)
    (hW_K1'_ne : Nonempty W_K1') :
    ∃ τ_wit : HilbertHalfSpace F,
      (∀ᶠ z in 𝓝 (fun w ↦ (τ_wit w : ℂ)),
        LandsIn ((Z0JoinGlob M 𝔫 c₀ c_q g_q).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left W₀) ∧
      LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g_q • τ_wit)).left W_K1' := by
  have _ : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  have _ : AlgebraicGeometry.IsIntegral (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.left :=
    isIntegral_Z0JoinGlob M 𝔫 c₀ c_q hg
  have h_od_K1 := open_dense_landsIn_of_isIntegral (Z := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫))
    (pt := fun τ ↦ ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left)
    (fun z₀ hz₀ ↦ holomorphicAt_orbitK1Closure_point M 𝔫 c₀ (muLine P 𝔫) hz₀)
    (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).isSeparatingFamily hW_K1'_ne
  have h_od_Z0 := open_dense_landsIn_of_isIntegral
    (Z := (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.left)
    (pt := fun τ ↦ ((Z0JoinGlob M 𝔫 c₀ c_q g_q).point τ).left)
    (fun z₀ hz₀ ↦ holomorphicAt_Z0JoinGlob_left M 𝔫 c₀ c_q hg hz₀)
    (Z0JoinGlob M 𝔫 c₀ c_q g_q).isSeparatingFamily hW₀_ne
  obtain ⟨z_k1, _, hz_k1_half, hz_k1_lands⟩ :=
    h_od_K1.2 (halfSpaceSet F) isOpen_halfSpaceSet le_rfl ⟨fun _ ↦ Complex.I, fun _ ↦ by simp⟩
  let τ_k1 : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z_k1 w)
  let τ_0 : HilbertHalfSpace F := g_q⁻¹ • τ_k1
  let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun z w ↦ ((g_q • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
  have hcont : ContinuousAt mob (fun w ↦ (τ_0 w : ℂ)) :=
    (analyticAt_gl2Plus_mobius hg (fun w ↦ (τ_0 w).im_pos)).continuousAt
  have hmob_eq : mob (fun w ↦ (τ_0 w : ℂ)) = z_k1 := by
    ext w; dsimp only [mob]
    have hτ0 : (fun v ↦ UpperHalfPlane.ofComplex (τ_0 v : ℂ)) = τ_0 :=
      funext fun v ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ_0 v).im_pos
    have hgτ0 : g_q • τ_0 = τ_k1 := by
      dsimp only [τ_0]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
    rw [hτ0, hgτ0]
    exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz_k1_half w))
  have hnhd_mob : ∀ᶠ z in 𝓝 (fun w ↦ (τ_0 w : ℂ)),
      mob z ∈ {z ∈ halfSpaceSet F | LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point
        (fun w ↦ UpperHalfPlane.ofComplex (z w))).left W_K1'} := by
    refine hcont.eventually ?_
    rw [hmob_eq]
    exact h_od_K1.1.mem_nhds ⟨hz_k1_half, hz_k1_lands⟩
  have hnhd_k1 : ∀ᶠ z in 𝓝 (fun w ↦ (τ_0 w : ℂ)),
      LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point
        (g_q • fun w ↦ UpperHalfPlane.ofComplex (z w))).left W_K1' := by
    filter_upwards [hnhd_mob] with z hz
    have heq : (fun w ↦ UpperHalfPlane.ofComplex (mob z w)) = g_q • fun w ↦ UpperHalfPlane.ofComplex (z w) :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos
        ((g_q • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos
    have h2 := hz.2
    rwa [heq] at h2
  obtain ⟨U_nb, hU_nb_sub, hU_nb_open, hU_nb_mem⟩ :=
    mem_nhds_iff.mp (hnhd_k1.and (isOpen_halfSpaceSet.mem_nhds (fun w ↦ (τ_0 w).im_pos)))
  obtain ⟨z_wit, hz_wit_nb, hz_wit_half, hz_wit_Z0⟩ :=
    h_od_Z0.2 U_nb hU_nb_open (fun z hz ↦ (hU_nb_sub hz).2) ⟨_, hU_nb_mem⟩
  let τ_wit : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z_wit w)
  have hz_wit_eq : (fun w ↦ (τ_wit w : ℂ)) = z_wit := funext fun w ↦
    congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz_wit_half w))
  have hz_lands : ∀ᶠ z in 𝓝 (fun w ↦ (τ_wit w : ℂ)),
      LandsIn ((Z0JoinGlob M 𝔫 c₀ c_q g_q).point (fun w ↦ UpperHalfPlane.ofComplex (z w))).left W₀ := by
    rw [hz_wit_eq]
    exact Filter.Eventually.mono (h_od_Z0.1.mem_nhds ⟨hz_wit_half, hz_wit_Z0⟩) fun _ hz ↦ hz.2
  exact ⟨τ_wit, hz_lands, (hU_nb_sub hz_wit_nb).1⟩

/-- Constructs `Z0QExpSetup U 𝔫 q ch` unconditionally. -/
def mkZ0QExpSetup (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (q : Quotient (cuspDiaSetoid p 𝔫)) (ch : GeneralCuspLiftChoice U 𝔫 q) :
    Z0QExpSetup U 𝔫 q ch :=
  let M := U.G; let c₀ := ch.c₀; let c_q := ch.c_q; let g_q := ch.g_q; let hg := ch.hg_q_gl2
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  let _ : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let _ : AlgebraicGeometry.IsIntegral (M.C0_aug c_q).scheme.left :=
    (rmAugMinCompactData (M.X c_q) (M.C_aug c_q)).integral_lo
  let _ : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let _ : AlgebraicGeometry.IsIntegral (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.left :=
    isIntegral_Z0JoinGlob M 𝔫 c₀ c_q hg
  let exV₁ := exists_isAffineOpen_mem_and_subset
    (show genericPoint (orbitBaseScheme M 𝔫 c₀) ∈ (⊤ : (orbitBaseScheme M 𝔫 c₀).Opens) from trivial)
  let V₁ := exV₁.choose
  let hV₁_aff : IsAffineOpen V₁ := exV₁.choose_spec.1
  let hgenV₁ : genericPoint (orbitBaseScheme M 𝔫 c₀) ∈ V₁ := exV₁.choose_spec.2.1
  let V₂ := (rmAugC0Bundle (M.C0_aug c_q)).opens (Sum.inl 0)
  have hr1 : 1 < M.r c_q := by have := M.hr3 c_q; omega
  have _ : Finite (RMLevelIndex (P.t c_q) (M.e c_q) (M.r c_q * M.r c_q * 1)) := inferInstance
  let hV₂_aff : IsAffineOpen V₂ :=
    Classical.choose ((isProjEmbedding_rmAugC0Bundle (M.C0_aug c_q)).exists_affine_chart (Sum.inl 0))
  let hV₂_ne : Nonempty V₂ := v2_nonempty_rmAugC0Bundle M c_q
  let exζT := exists_zetaLevelComplex_in_s7OGlob M c_q
  let ζ_T := exζT.choose
  let hζ_T := exζT.choose_spec
  let U_fac : ∀ b : Bool, (z0BoolTarget M 𝔫 c₀ c_q b).left.Opens
    | false => V₁ | true => V₂
  let hU_fac : ∀ b, IsAffineOpen (U_fac b) := fun b ↦ match b with
    | false => hV₁_aff | true => hV₂_aff
  let hV_pb : IsAffineOpen (Finset.univ.inf fun b : Bool ↦
      (Pi.π (z0BoolTarget M 𝔫 c₀ c_q) b).left ⁻¹ᵁ U_fac b) :=
    (isAffineOpen_pi_inf_opens (z0BoolTarget M 𝔫 c₀ c_q) U_fac hU_fac).1
  let V_pb := Finset.univ.inf fun b : Bool ↦ (Pi.π (z0BoolTarget M 𝔫 c₀ c_q) b).left ⁻¹ᵁ U_fac b
  let W₀ := (joinToBool M 𝔫 c₀ c_q g_q).left ⁻¹ᵁ V_pb
  have _ : IsClosedImmersion (joinToBool M 𝔫 c₀ c_q g_q).left :=
    isClosedImmersion_joinToBool M 𝔫 c₀ c_q g_q
  let hW₀_aff : IsAffineOpen W₀ := hV_pb.preimage (joinToBool M 𝔫 c₀ c_q g_q).left
  have hW₀_le₁ : W₀ ≤ (joinToBase M 𝔫 c₀ c_q g_q).left ⁻¹ᵁ V₁ := by
    intro x hx
    have hx' : (joinToBool M 𝔫 c₀ c_q g_q).left x ∈ (Pi.π (z0BoolTarget M 𝔫 c₀ c_q) false).left ⁻¹ᵁ V₁ :=
      Finset.inf_le (f := fun b ↦ (Pi.π (z0BoolTarget M 𝔫 c₀ c_q) b).left ⁻¹ᵁ U_fac b)
        (Finset.mem_univ false) hx
    change (joinToBool M 𝔫 c₀ c_q g_q ≫ Pi.π (z0BoolTarget M 𝔫 c₀ c_q) false).left x ∈ V₁ at hx'
    dsimp only [joinToBool] at hx'; erw [limit.lift_π] at hx'; exact hx'
  have hW₀_le₂ : W₀ ≤ (joinToC0 M 𝔫 c₀ c_q g_q).left ⁻¹ᵁ V₂ := by
    intro x hx
    have hx' : (joinToBool M 𝔫 c₀ c_q g_q).left x ∈ (Pi.π (z0BoolTarget M 𝔫 c₀ c_q) true).left ⁻¹ᵁ V₂ :=
      Finset.inf_le (f := fun b ↦ (Pi.π (z0BoolTarget M 𝔫 c₀ c_q) b).left ⁻¹ᵁ U_fac b)
        (Finset.mem_univ true) hx
    change (joinToBool M 𝔫 c₀ c_q g_q ≫ Pi.π (z0BoolTarget M 𝔫 c₀ c_q) true).left x ∈ V₂ at hx'
    dsimp only [joinToBool] at hx'; erw [limit.lift_π] at hx'; exact hx'
  have _ : IsDominant (joinToBase M 𝔫 c₀ c_q g_q).left := isDominant_joinToBase M 𝔫 c₀ c_q g_q
  have _ : IsDominant (joinToC0 M 𝔫 c₀ c_q g_q).left := isDominant_joinToC0 M 𝔫 c₀ c_q g_q
  have hgenW₀ : genericPoint (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.left ∈ W₀ := by
    change (joinToBool M 𝔫 c₀ c_q g_q).left (genericPoint _) ∈ V_pb
    have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
    dsimp only [V_pb]
    rw [huniv, Finset.inf_insert, Finset.inf_singleton]
    refine ⟨?_, ?_⟩
    · change (joinToBool M 𝔫 c₀ c_q g_q ≫ Pi.π (z0BoolTarget M 𝔫 c₀ c_q) false).left (genericPoint _) ∈ V₁
      dsimp only [joinToBool]; erw [limit.lift_π]; change (joinToBase M 𝔫 c₀ c_q g_q).left (genericPoint _) ∈ V₁
      rwa [map_genericPoint_of_isDominant]
    · change (joinToBool M 𝔫 c₀ c_q g_q ≫ Pi.π (z0BoolTarget M 𝔫 c₀ c_q) true).left (genericPoint _) ∈ V₂
      dsimp only [joinToBool]; erw [limit.lift_π]; change (joinToC0 M 𝔫 c₀ c_q g_q).left (genericPoint _) ∈ V₂
      rw [map_genericPoint_of_isDominant]
      exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V₂
  let U_K1 := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let W_K1 := ch.td_q.qd.ch.W_K1
  have _ : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left :=
    isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
  have hgen_WK1 : genericPoint U_K1 ∈ W_K1 := by
    let _ : Nonempty W_K1 := ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point ch.td_q.qd.ch.τ₀).left
      (closedPoint ℂ), ch.td_q.qd.ch.hW_K1_pt trivial⟩⟩
    exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W_K1
  have hgen_preV1 : genericPoint U_K1 ∈ (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ⁻¹ᵁ V₁ := by
    change (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left (genericPoint U_K1) ∈ V₁
    rwa [map_genericPoint_of_isDominant]
  let ex_r := ch.td_q.qd.ch.hW_K1_aff.exists_basicOpen_le ⟨genericPoint U_K1, hgen_preV1⟩ hgen_WK1
  let r_K1 := ex_r.choose
  let hr_K1_le := ex_r.choose_spec.1
  let hgen_K1' := ex_r.choose_spec.2
  have hr_K1_ne : r_K1 ≠ 0 := fun h0 ↦ by
    have : genericPoint U_K1 ∈ U_K1.basicOpen (0 : Γ(U_K1, W_K1)) := h0 ▸ hgen_K1'
    rw [Scheme.basicOpen_zero] at this; exact this
  let ex_τ := exists_joint_τ_wit M 𝔫 c₀ c_q hg W₀ ⟨⟨genericPoint _, hgenW₀⟩⟩
    (U_K1.basicOpen r_K1) ⟨⟨genericPoint U_K1, hgen_K1'⟩⟩
  { V₁ := V₁, hV₁_aff := hV₁_aff, hgenV₁ := hgenV₁
    V₂ := V₂, hV₂_aff := hV₂_aff, hV₂_eq := rfl, hV₂_ne := hV₂_ne
    ζ_T := ζ_T, hζ_T := hζ_T
    W₀ := W₀, hW₀_aff := hW₀_aff, hW₀_eq := rfl, hW₀_le₁ := hW₀_le₁, hW₀_le₂ := hW₀_le₂, hgenW₀ := hgenW₀
    r_K1 := r_K1, hW_K1'_le_W := U_K1.basicOpen_le r_K1, hW_K1'_le_V₁ := hr_K1_le
    hgen_K1' := hgen_K1', hr_K1_ne := hr_K1_ne, τ_wit := ex_τ.choose
    hτ_wit_Z0 := ex_τ.choose_spec.1, hτ_wit_K1 := ex_τ.choose_spec.2 }

end Z0QExpSetup

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
