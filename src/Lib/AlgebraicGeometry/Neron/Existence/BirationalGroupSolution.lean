module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupOne
import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMulChartsLeftMul
import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupTrans
import Mathlib.Tactic.Lemma

/-!
# Global Inverse and Group Scheme Structure (BLR §5.3)

Constructs `inv₀ : X ⟶ T.gluedOver` and the global inverse `gluedInv : T.gluedOver ⟶ T.gluedOver`,
equips `T.gluedOver` with `GrpObj`, and proves `exists_grpObj_of_strictBirationalGroupLaw`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence.StrictBirationalGroupLaw.TransGlueSystem

variable {S : Scheme.{u}} {X : Over S} {L : StrictBirationalGroupLaw X}

/-! ### 1. Cancellation, inverse uniqueness, and left-translation helper -/

lemma eq_gluedOne_of_mul_sec_eq [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X)
    {Z : Over S} [UniversallyOpen Z.hom] [IsReduced (Z ⊗ T.gluedOver).left] (d : OverSection X) (z : Z ⟶ T.gluedOver)
    (hz : T.gmul hDense z (toUnit Z ≫ secHom d ≫ T.chartι none) = toUnit Z ≫ secHom d ≫ T.chartι none) :
    z = toUnit Z ≫ T.gluedOne hDense := by
  have hlid := T.left_id_of_sec_mul_eq hDense d z hz
  have hcomp := congrArg (lift (𝟙 Z) (toUnit Z ≫ T.gluedOne hDense) ≫ ·) hlid
  simpa only [T.comp_gmul hDense, lift_snd, ← Category.assoc (lift _ _), lift_fst, Category.id_comp, T.gmul_one hDense] using hcomp

lemma inv_unique [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) {Z : Over S} {l f r : Z ⟶ T.gluedOver}
    (hl : T.gmul hDense l f = toUnit Z ≫ T.gluedOne hDense) (hr : T.gmul hDense f r = toUnit Z ≫ T.gluedOne hDense) :
    l = r := by
  calc l = T.gmul hDense l (toUnit Z ≫ T.gluedOne hDense) := (T.gmul_one hDense l).symm
    _ = T.gmul hDense l (T.gmul hDense f r) := by rw [hr]
    _ = T.gmul hDense (T.gmul hDense l f) r := (T.gmul_assoc hDense l f r).symm
    _ = r := by rw [hl, T.one_gmul hDense]

lemma comp_leftMulSec [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) {Z : Over S} (f : Z ⟶ T.gluedOver) (a : OverSection X) :
    f ≫ T.leftMulSec hDense a = T.gmul hDense (toUnit Z ≫ secHom a ≫ T.chartι none) f := by
  rw [leftMulSec, ← Category.assoc, ← T.chartι_none_left_gluedMul hDense, ← Category.assoc]; congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, tensorHom_fst, Category.assoc, lift_fst_assoc, lift_fst]; ext1
    simp only [Over.comp_left, Over.homMk_left]
    rw [← Category.assoc f.left, Over.w_assoc f, Category.assoc]; rfl
  · simp only [Category.assoc, lift_snd, Category.comp_id, tensorHom_snd]

/-! ### 2. Local right/left inverses on `X` -/

def rgDomR (L : StrictBirationalGroupLaw X) (b : OverSection X) : X.left.Opens := rightGraph b ⁻¹ᵁ L.leftShear.source
def rgMapR (L : StrictBirationalGroupLaw X) (b : OverSection X) : (rgDomR L b).toScheme ⟶ X.left :=
  opensLift L.leftShear.source ((rgDomR L b).ι ≫ rightGraph b) (fun u ↦ show ((rgDomR L b).ι ≫ rightGraph b) u ∈ L.leftShear.source from u.2) ≫ (X ⊗ X).left.homOfLE L.leftShear_le ≫ L.mulHom
lemma rgMapR_over (L : StrictBirationalGroupLaw X) (b : OverSection X) : rgMapR L b ≫ X.hom = (rgDomR L b).ι ≫ X.hom := by
  dsimp only [rgMapR]; rw [Category.assoc, Category.assoc, L.mulOver, Scheme.homOfLE_ι_assoc, opensLift_ι_assoc, Category.assoc, ← Over.w (fst X X), reassoc_of% (show rightGraph b ≫ prodFst X = 𝟙 _ from pullback.lift_fst _ _ _)]
def invDomR (L : StrictBirationalGroupLaw X) (b y : OverSection X) : X.left.Opens := (rgDomR L b).ι ''ᵁ (rgMapR L b ⁻¹ᵁ (leftGraph y ⁻¹ᵁ invPairDomR L))

def rgDomL (L : StrictBirationalGroupLaw X) (c : OverSection X) : X.left.Opens := leftGraph c ⁻¹ᵁ L.rightShear.source
def rgMapL (L : StrictBirationalGroupLaw X) (c : OverSection X) : (rgDomL L c).toScheme ⟶ X.left :=
  opensLift L.rightShear.source ((rgDomL L c).ι ≫ leftGraph c) (fun u ↦ show ((rgDomL L c).ι ≫ leftGraph c) u ∈ L.rightShear.source from u.2) ≫ (X ⊗ X).left.homOfLE L.rightShear_le ≫ L.mulHom
lemma rgMapL_over (L : StrictBirationalGroupLaw X) (c : OverSection X) : rgMapL L c ≫ X.hom = (rgDomL L c).ι ≫ X.hom := by
  dsimp only [rgMapL]; rw [Category.assoc, Category.assoc, L.mulOver, Scheme.homOfLE_ι_assoc, opensLift_ι_assoc, Category.assoc, ← Over.w (snd X X), reassoc_of% (show leftGraph c ≫ prodSnd X = 𝟙 _ from pullback.lift_snd _ _ _)]
def invDomL (L : StrictBirationalGroupLaw X) (c z : OverSection X) : X.left.Opens := (rgDomL L c).ι ''ᵁ (rgMapL L c ⁻¹ᵁ (rightGraph z ⁻¹ᵁ invPairDomL L))

def localRightInv [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) (b y : OverSection X) :
    { r : Over.mk ((invDomR L b y).ι ≫ X.hom) ⟶ T.gluedOver //
      ∀ {W : Over S} (hW : W ⟶ Over.mk ((invDomR L b y).ι ≫ X.hom)),
        T.gmul hDense (hW ≫ Over.homMk (invDomR L b y).ι rfl ≫ T.chartι none) (hW ≫ r) = toUnit W ≫ T.gluedOne hDense } := by
  let U := invDomR L b y; let Z := Over.mk (U.ι ≫ X.hom); let j := T.chartι none; let hU_le : U ≤ rgDomR L b := fun _ ⟨u, _, h⟩ ↦ h ▸ u.2
  let x_X : Z ⟶ X := Over.homMk U.ι rfl; let x_rg := X.left.homOfLE hU_le
  let xb_X : Z ⟶ X := Over.homMk (x_rg ≫ rgMapR L b) (by rw [Category.assoc, rgMapR_over, Scheme.homOfLE_ι_assoc]; rfl)
  let m_xb := x_rg ≫ opensLift L.leftShear.source ((rgDomR L b).ι ≫ rightGraph b) (fun u ↦ show ((rgDomR L b).ι ≫ rightGraph b) u ∈ L.leftShear.source from u.2) ≫ (X ⊗ X).left.homOfLE L.leftShear_le
  have hm_xb : m_xb ≫ L.mulDom.ι = (lift x_X (toUnit Z ≫ secHom b)).left := by
    dsimp only [m_xb]; rw [Category.assoc, Category.assoc, Scheme.homOfLE_ι, opensLift_ι, Scheme.homOfLE_ι_assoc]; apply pullback.hom_ext
    · rw [Over.lift_left, pullback.lift_fst, Category.assoc, show rightGraph b ≫ pullback.fst X.hom X.hom = 𝟙 _ from pullback.lift_fst _ _ _, Category.comp_id]; rfl
    · rw [Over.lift_left, pullback.lift_snd, Category.assoc, show rightGraph b ≫ pullback.snd X.hom X.hom = X.hom ≫ b.1 from pullback.lift_snd _ _ _, ← Category.assoc]; rfl
  have hxb_gmul : T.gmul hDense (x_X ≫ j) (toUnit Z ≫ secHom b ≫ j) = xb_X ≫ j := by ext1; rw [← Category.assoc (toUnit Z), T.gmul_mulDom hDense x_X (toUnit Z ≫ secHom b) m_xb hm_xb]; rfl
  let ab := xb_X.left ≫ leftGraph y
  have hab_mem : ∀ u : U.toScheme, ab u ∈ invPairDomR L := fun u ↦ by
    obtain ⟨v, hv, hvu⟩ := u.2; have hEq : x_rg u = v := (rgDomR L b).ι.isOpenEmbedding.injective (by change (x_rg ≫ (rgDomR L b).ι) u = _; rw [Scheme.homOfLE_ι]; exact hvu.symm)
    change leftGraph y (rgMapR L b (x_rg u)) ∈ invPairDomR L; rw [hEq]; exact hv
  let ab_src := opensLift L.leftShear.source ab (fun u ↦ let ⟨v, _, hv⟩ := hab_mem u; hv ▸ v.2); let ab_sh := ab_src ≫ L.leftShear.iso.hom ≫ L.leftShear.target.ι ≫ (β_ X X).hom.left
  have hab_sh : ∀ u : U.toScheme, ab_sh u ∈ L.leftShear.target := fun u ↦ by
    obtain ⟨v, hv, hvu⟩ := hab_mem u; have hEq : ab_src u = v := L.leftShear.source.ι.isOpenEmbedding.injective (by change (ab_src ≫ L.leftShear.source.ι) u = _; rw [opensLift_ι]; exact hvu.symm)
    change (L.leftShear.iso.hom ≫ L.leftShear.target.ι ≫ (β_ X X).hom.left) (ab_src u) ∈ _; rw [hEq]; exact hv
  let ab_tgt := opensLift L.leftShear.target ab_sh hab_sh; let w_ls := ab_tgt ≫ L.leftShear.iso.inv; have hxb_w : xb_X.left ≫ X.hom = U.ι ≫ X.hom := Over.w xb_X
  have hw_over : (w_ls ≫ L.leftShear.source.ι ≫ prodSnd X) ≫ X.hom = Z.hom := by
    have hab_over : ab ≫ (X ⊗ X).hom = U.ι ≫ X.hom := by dsimp only [ab]; rw [Category.assoc, ← Over.w (fst X X), Over.fst_left, reassoc_of% (show leftGraph y ≫ pullback.fst X.hom X.hom = X.hom ≫ y.1 from pullback.lift_fst _ _ _), y.2, Category.comp_id, hxb_w]
    dsimp only [w_ls, Z]; rw [Category.assoc, Category.assoc, Category.assoc, Over.w (snd X X), show L.leftShear.iso.inv ≫ L.leftShear.source.ι ≫ (X ⊗ X).hom = L.leftShear.target.ι ≫ (X ⊗ X).hom from L.leftShear.symm.over, opensLift_ι_assoc]
    dsimp only [ab_sh]; rw [Category.assoc, Category.assoc, Category.assoc, Over.w (β_ X X).hom, L.leftShear.over, opensLift_ι_assoc, hab_over]; rfl
  let w_X : Z ⟶ X := Over.homMk (w_ls ≫ L.leftShear.source.ι ≫ prodSnd X) hw_over; let m_ab := ab_src ≫ (X ⊗ X).left.homOfLE L.leftShear_le
  have hm_ab : m_ab ≫ L.mulDom.ι = (lift (toUnit Z ≫ secHom y) xb_X).left := by
    dsimp only [m_ab]; rw [Category.assoc, Scheme.homOfLE_ι, opensLift_ι]; apply pullback.hom_ext
    · rw [Over.lift_left, pullback.lift_fst, Category.assoc, show leftGraph y ≫ pullback.fst X.hom X.hom = X.hom ≫ y.1 from pullback.lift_fst _ _ _, ← Category.assoc, hxb_w]; rfl
    · rw [Over.lift_left, pullback.lift_snd, Category.assoc, show leftGraph y ≫ pullback.snd X.hom X.hom = 𝟙 _ from pullback.lift_snd _ _ _, Category.comp_id]
  let yxb_X : Z ⟶ X := Over.homMk (m_ab ≫ L.mulHom) (by rw [Category.assoc, L.mulOver, reassoc_of% hm_ab, ← Over.w (snd X X), Over.snd_left, Over.lift_left, pullback.lift_snd_assoc, hxb_w]; rfl)
  let m_abw := w_ls ≫ (X ⊗ X).left.homOfLE L.leftShear_le
  have hm_abw : m_abw ≫ L.mulDom.ι = (lift yxb_X w_X).left := by
    have hinv_fst : L.leftShear.iso.inv ≫ L.leftShear.source.ι ≫ prodFst X = L.leftShear.target.ι ≫ prodFst X := by rw [← L.leftShear_fst, Iso.inv_hom_id_assoc]
    dsimp only [m_abw]; rw [Category.assoc, Scheme.homOfLE_ι]; apply pullback.hom_ext
    · rw [Over.lift_left, pullback.lift_fst, Category.assoc, show pullback.fst X.hom X.hom = prodFst X from rfl, show w_ls ≫ L.leftShear.source.ι ≫ prodFst X = ab_tgt ≫ L.leftShear.target.ι ≫ prodFst X by dsimp only [w_ls]; rw [Category.assoc, hinv_fst], opensLift_ι_assoc]
      dsimp only [ab_sh]; rw [Category.assoc, Category.assoc, Category.assoc, Over.braiding_hom_left, show (pullbackSymmetry X.hom X.hom).hom ≫ prodFst X = prodSnd X from pullbackSymmetry_hom_comp_fst _ _, L.leftShear_snd]; rfl
    · rw [Over.lift_left, pullback.lift_snd]; rfl
  have hm_abw_mul : m_abw ≫ L.mulHom = (toUnit Z ≫ secHom y).left := by
    dsimp only [m_abw, w_ls]; rw [Category.assoc, Category.assoc, L.leftShear_inv_mul, opensLift_ι_assoc]
    dsimp only [ab_sh]; rw [Category.assoc, Category.assoc, Category.assoc, Over.braiding_hom_left, show (pullbackSymmetry X.hom X.hom).hom ≫ prodSnd X = prodFst X from pullbackSymmetry_hom_comp_snd _ _, L.leftShear_fst, opensLift_ι_assoc]
    dsimp only [ab]; rw [Category.assoc, show leftGraph y ≫ prodFst X = X.hom ≫ y.1 from pullback.lift_fst _ _ _, ← Category.assoc, hxb_w]; rfl
  let r : Z ⟶ T.gluedOver := T.gmul hDense (toUnit Z ≫ secHom b ≫ j) (w_X ≫ j)
  have hy_xr : T.gmul hDense (toUnit Z ≫ secHom y ≫ j) (T.gmul hDense (x_X ≫ j) r) = toUnit Z ≫ secHom y ≫ j := by
    dsimp only [r]; rw [← T.gmul_assoc hDense (x_X ≫ j), hxb_gmul, ← T.gmul_assoc hDense (toUnit Z ≫ secHom y ≫ j)]
    have hyxb : T.gmul hDense (toUnit Z ≫ secHom y ≫ j) (xb_X ≫ j) = yxb_X ≫ j := by ext1; rw [← Category.assoc (toUnit Z), T.gmul_mulDom hDense _ xb_X m_ab hm_ab]; rfl
    rw [hyxb]; ext1; rw [T.gmul_mulDom hDense yxb_X w_X m_abw hm_abw, ← Category.assoc, hm_abw_mul]; rfl
  have : Smooth Z.hom := MorphismProperty.comp_mem _ U.ι X.hom inferInstance inferInstance
  have : UniversallyOpen Z.hom := inferInstance; have : IsReduced (Z ⊗ T.gluedOver).left := isReduced_overTensor
  refine ⟨r, fun {W} hW ↦ ?_⟩; simpa only [T.comp_gmul hDense, ← Category.assoc hW, comp_toUnit] using congrArg (hW ≫ ·) (T.eq_gluedOne_of_sec_mul_eq hDense y _ hy_xr)

def localLeftInv [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) (c z : OverSection X) :
    { l : Over.mk ((invDomL L c z).ι ≫ X.hom) ⟶ T.gluedOver //
      ∀ {W : Over S} (hW : W ⟶ Over.mk ((invDomL L c z).ι ≫ X.hom)),
        T.gmul hDense (hW ≫ l) (hW ≫ Over.homMk (invDomL L c z).ι rfl ≫ T.chartι none) = toUnit W ≫ T.gluedOne hDense } := by
  let U := invDomL L c z; let Z := Over.mk (U.ι ≫ X.hom); let j := T.chartι none; let hU_le : U ≤ rgDomL L c := fun _ ⟨u, _, h⟩ ↦ h ▸ u.2
  let x_X : Z ⟶ X := Over.homMk U.ι rfl; let x_rg := X.left.homOfLE hU_le
  let cx_X : Z ⟶ X := Over.homMk (x_rg ≫ rgMapL L c) (by rw [Category.assoc, rgMapL_over, Scheme.homOfLE_ι_assoc]; rfl)
  let m_cx := x_rg ≫ opensLift L.rightShear.source ((rgDomL L c).ι ≫ leftGraph c) (fun u ↦ show ((rgDomL L c).ι ≫ leftGraph c) u ∈ L.rightShear.source from u.2) ≫ (X ⊗ X).left.homOfLE L.rightShear_le
  have hm_cx : m_cx ≫ L.mulDom.ι = (lift (toUnit Z ≫ secHom c) x_X).left := by
    dsimp only [m_cx]; rw [Category.assoc, Category.assoc, Scheme.homOfLE_ι, opensLift_ι, Scheme.homOfLE_ι_assoc]; apply pullback.hom_ext
    · rw [Over.lift_left, pullback.lift_fst, Category.assoc, show leftGraph c ≫ pullback.fst X.hom X.hom = X.hom ≫ c.1 from pullback.lift_fst _ _ _, ← Category.assoc]; rfl
    · rw [Over.lift_left, pullback.lift_snd, Category.assoc, show leftGraph c ≫ pullback.snd X.hom X.hom = 𝟙 _ from pullback.lift_snd _ _ _, Category.comp_id]; rfl
  have hcx_gmul : T.gmul hDense (toUnit Z ≫ secHom c ≫ j) (x_X ≫ j) = cx_X ≫ j := by ext1; rw [← Category.assoc (toUnit Z), T.gmul_mulDom hDense (toUnit Z ≫ secHom c) x_X m_cx hm_cx]; rfl
  let cd := cx_X.left ≫ rightGraph z
  have hcd_mem : ∀ u : U.toScheme, cd u ∈ invPairDomL L := fun u ↦ by
    obtain ⟨v, hv, hvu⟩ := u.2; have hEq : x_rg u = v := (rgDomL L c).ι.isOpenEmbedding.injective (by change (x_rg ≫ (rgDomL L c).ι) u = _; rw [Scheme.homOfLE_ι]; exact hvu.symm)
    change rightGraph z (rgMapL L c (x_rg u)) ∈ invPairDomL L; rw [hEq]; exact hv
  let cd_src := opensLift L.rightShear.source cd (fun u ↦ let ⟨v, _, hv⟩ := hcd_mem u; hv ▸ v.2); let cd_sh := cd_src ≫ L.rightShear.iso.hom ≫ L.rightShear.target.ι ≫ (β_ X X).hom.left
  have hcd_sh : ∀ u : U.toScheme, cd_sh u ∈ L.rightShear.target := fun u ↦ by
    obtain ⟨v, hv, hvu⟩ := hcd_mem u; have hEq : cd_src u = v := L.rightShear.source.ι.isOpenEmbedding.injective (by change (cd_src ≫ L.rightShear.source.ι) u = _; rw [opensLift_ι]; exact hvu.symm)
    change (L.rightShear.iso.hom ≫ L.rightShear.target.ι ≫ (β_ X X).hom.left) (cd_src u) ∈ _; rw [hEq]; exact hv
  let cd_tgt := opensLift L.rightShear.target cd_sh hcd_sh; let v_rs := cd_tgt ≫ L.rightShear.iso.inv; have hcx_w : cx_X.left ≫ X.hom = U.ι ≫ X.hom := Over.w cx_X
  have hv_over : (v_rs ≫ L.rightShear.source.ι ≫ prodFst X) ≫ X.hom = Z.hom := by
    have hcd_over : cd ≫ (X ⊗ X).hom = U.ι ≫ X.hom := by dsimp only [cd]; rw [Category.assoc, ← Over.w (fst X X), Over.fst_left, reassoc_of% (show rightGraph z ≫ pullback.fst X.hom X.hom = 𝟙 _ from pullback.lift_fst _ _ _), hcx_w]
    dsimp only [v_rs, Z]; rw [Category.assoc, Category.assoc, Category.assoc, Over.w (fst X X), show L.rightShear.iso.inv ≫ L.rightShear.source.ι ≫ (X ⊗ X).hom = L.rightShear.target.ι ≫ (X ⊗ X).hom from L.rightShear.symm.over, opensLift_ι_assoc]
    dsimp only [cd_sh]; rw [Category.assoc, Category.assoc, Category.assoc, Over.w (β_ X X).hom, L.rightShear.over, opensLift_ι_assoc, hcd_over]; rfl
  let v_X : Z ⟶ X := Over.homMk (v_rs ≫ L.rightShear.source.ι ≫ prodFst X) hv_over; let m_cd := cd_src ≫ (X ⊗ X).left.homOfLE L.rightShear_le
  have hm_cd : m_cd ≫ L.mulDom.ι = (lift cx_X (toUnit Z ≫ secHom z)).left := by
    dsimp only [m_cd]; rw [Category.assoc, Scheme.homOfLE_ι, opensLift_ι]; apply pullback.hom_ext
    · rw [Over.lift_left, pullback.lift_fst, Category.assoc, show rightGraph z ≫ pullback.fst X.hom X.hom = 𝟙 _ from pullback.lift_fst _ _ _, Category.comp_id]
    · rw [Over.lift_left, pullback.lift_snd, Category.assoc, show rightGraph z ≫ pullback.snd X.hom X.hom = X.hom ≫ z.1 from pullback.lift_snd _ _ _, ← Category.assoc, hcx_w]; rfl
  let cxz_X : Z ⟶ X := Over.homMk (m_cd ≫ L.mulHom) (by rw [Category.assoc, L.mulOver, reassoc_of% hm_cd, ← Over.w (fst X X), Over.fst_left, Over.lift_left, pullback.lift_fst_assoc, hcx_w]; rfl)
  let m_vcd := v_rs ≫ (X ⊗ X).left.homOfLE L.rightShear_le
  have hm_vcd : m_vcd ≫ L.mulDom.ι = (lift v_X cxz_X).left := by
    have hinv_snd : L.rightShear.iso.inv ≫ L.rightShear.source.ι ≫ prodSnd X = L.rightShear.target.ι ≫ prodSnd X := by rw [← L.rightShear_snd, Iso.inv_hom_id_assoc]
    dsimp only [m_vcd]; rw [Category.assoc, Scheme.homOfLE_ι]; apply pullback.hom_ext
    · rw [Over.lift_left, pullback.lift_fst]; rfl
    · rw [Over.lift_left, pullback.lift_snd, Category.assoc, show pullback.snd X.hom X.hom = prodSnd X from rfl, show v_rs ≫ L.rightShear.source.ι ≫ prodSnd X = cd_tgt ≫ L.rightShear.target.ι ≫ prodSnd X by dsimp only [v_rs]; rw [Category.assoc, hinv_snd], opensLift_ι_assoc]
      dsimp only [cd_sh]; rw [Category.assoc, Category.assoc, Category.assoc, Over.braiding_hom_left, show (pullbackSymmetry X.hom X.hom).hom ≫ prodSnd X = prodFst X from pullbackSymmetry_hom_comp_snd _ _, L.rightShear_fst]; rfl
  have hm_vcd_mul : m_vcd ≫ L.mulHom = (toUnit Z ≫ secHom z).left := by
    dsimp only [m_vcd, v_rs]; rw [Category.assoc, Category.assoc, L.rightShear_inv_mul, opensLift_ι_assoc]
    dsimp only [cd_sh]; rw [Category.assoc, Category.assoc, Category.assoc, Over.braiding_hom_left, show (pullbackSymmetry X.hom X.hom).hom ≫ prodFst X = prodSnd X from pullbackSymmetry_hom_comp_fst _ _, L.rightShear_snd, opensLift_ι_assoc]
    dsimp only [cd]; rw [Category.assoc, show rightGraph z ≫ prodSnd X = X.hom ≫ z.1 from pullback.lift_snd _ _ _, ← Category.assoc, hcx_w]; rfl
  let l : Z ⟶ T.gluedOver := T.gmul hDense (v_X ≫ j) (toUnit Z ≫ secHom c ≫ j)
  have hlx_z : T.gmul hDense (T.gmul hDense l (x_X ≫ j)) (toUnit Z ≫ secHom z ≫ j) = toUnit Z ≫ secHom z ≫ j := by
    dsimp only [l]; rw [T.gmul_assoc hDense (v_X ≫ j), hcx_gmul, T.gmul_assoc hDense (v_X ≫ j)]
    have hcxz : T.gmul hDense (cx_X ≫ j) (toUnit Z ≫ secHom z ≫ j) = cxz_X ≫ j := by ext1; rw [← Category.assoc (toUnit Z), T.gmul_mulDom hDense cx_X _ m_cd hm_cd]; rfl
    rw [hcxz]; ext1; rw [T.gmul_mulDom hDense v_X cxz_X m_vcd hm_vcd, ← Category.assoc, hm_vcd_mul]; rfl
  have : Smooth Z.hom := MorphismProperty.comp_mem _ U.ι X.hom inferInstance inferInstance
  have : UniversallyOpen Z.hom := inferInstance; have : IsReduced (Z ⊗ T.gluedOver).left := isReduced_overTensor
  refine ⟨l, fun {W} hW ↦ ?_⟩; simpa only [T.comp_gmul hDense, ← Category.assoc hW, comp_toUnit] using congrArg (hW ≫ ·) (T.eq_gluedOne_of_mul_sec_eq hDense z _ hlx_z)

/-! ### 3. Open covering lemmas for `invDomR` and `invDomL` -/

lemma iSup_invDomR_eq_top [Smooth X.hom] (L : StrictBirationalGroupLaw X) (hDense : HasFiberwiseDenseSections X) :
    (⨆ p : OverSection X × OverSection X, invDomR L p.1 p.2) = ⊤ := by
  refine eq_top_iff.2 fun x₀ _ ↦ Opens.mem_iSup.2 ?_
  let x_pb := X.left.fromSpecResidueField x₀; let s := x_pb ≫ X.hom; let X_K := pbScheme X s; let πX := pbπX X s; let πXX := pbπXX X s
  have : Smooth X_K.hom := inferInstanceAs (Smooth (pullback.snd X.hom s)); let x_K := pbSec X x_pb (rfl : x_pb ≫ X.hom = s); have hx_K : x_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _
  let W := πXX ⁻¹ᵁ invPairDomR L; have hW_d : Dense W.carrier := dense_pbXX_preimage s (X.hom x₀) (X.hom.residueFieldMap x₀) (X.hom.SpecMap_residueFieldMap_fromSpecResidueField x₀) (isSDense_invPairDomR L)
  obtain ⟨w, _, hwW⟩ := hW_d.inter_open_nonempty _ isOpen_univ ⟨(pullback.lift x_K x_K (by rw [hx_K])) default, trivial⟩
  have : UniversallyOpen (prodFst X_K) := inferInstanceAs (UniversallyOpen (pullback.fst X_K.hom X_K.hom))
  obtain ⟨y, w', hw'W, hw'y⟩ := exists_section_of_nonempty_fiberBaseChange X hDense X.hom x₀ ⟨prodFst X_K '' W.carrier, (prodFst X_K).isOpenMap _ W.isOpen⟩ ⟨⟨prodFst X_K w, w, hwW, rfl⟩⟩
  let y_K := pbSec X (s ≫ y.1) (by rw [Category.assoc, y.2, Category.comp_id]); have hy_K : y_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _
  obtain ⟨w₀, hw₀⟩ : w' ∈ Set.range (leftGraph (X := X_K) ⟨y_K, hy_K⟩) := by rw [range_leftGraph_fiber]; exact hw'y
  let U_w := leftGraph (X := X_K) ⟨y_K, hy_K⟩ ⁻¹ᵁ W
  obtain ⟨v, hv_Uw, hv_Vb⟩ := (dense_leftGraph_pb s x_K hx_K L.leftXDense_leftShear_target).inter_open_nonempty U_w.carrier U_w.isOpen ⟨w₀, show leftGraph (X := X_K) ⟨y_K, hy_K⟩ w₀ ∈ W from hw₀.symm ▸ hw'W⟩
  let lm := leftMulIso L s x_K hx_K; let Ub := leftMulSrc L s x_K hx_K; let Vb := leftMulTgt L s x_K hx_K; let V_b : X_K.left.Opens := Ub.ι ''ᵁ ((lm.hom ≫ Vb.ι) ⁻¹ᵁ U_w)
  obtain ⟨b, hb_mem⟩ := exists_section_of_nonempty_fiberBaseChange X hDense X.hom x₀ V_b ⟨⟨Ub.ι (lm.inv ⟨v, hv_Vb⟩), lm.inv ⟨v, hv_Vb⟩, by change (lm.inv ≫ lm.hom ≫ Vb.ι) ⟨v, hv_Vb⟩ ∈ U_w; rw [Iso.inv_hom_id_assoc]; exact hv_Uw, rfl⟩⟩
  let b_K := pbSec X (x_pb ≫ X.hom ≫ b.1) (by rw [Category.assoc, Category.assoc, b.2, Category.comp_id]); have hb_K : b_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _
  obtain ⟨u₀, hu₀_Uw, hu₀_eq⟩ := show b_K default ∈ V_b from hb_mem
  have hx_rg : b_K ≫ leftGraph (X := X_K) ⟨x_K, hx_K⟩ ≫ πXX = x_pb ≫ rightGraph b := pullback.hom_ext
    (by rw [show pullback.fst X.hom X.hom = prodFst X from rfl, Category.assoc, Category.assoc, pbπXX_fst, reassoc_of% (show leftGraph (X := X_K) ⟨x_K, hx_K⟩ ≫ prodFst X_K = X_K.hom ≫ x_K from pullback.lift_fst _ _ _), Category.assoc, reassoc_of% hb_K, pbSec_πX, show rightGraph b ≫ prodFst X = 𝟙 _ from pullback.lift_fst _ _ _, Category.comp_id])
    (by rw [show pullback.snd X.hom X.hom = prodSnd X from rfl, Category.assoc, Category.assoc, pbπXX_snd, reassoc_of% (show leftGraph (X := X_K) ⟨x_K, hx_K⟩ ≫ prodSnd X_K = 𝟙 _ from pullback.lift_snd _ _ _), pbSec_πX, Category.assoc, show rightGraph b ≫ prodSnd X = X.hom ≫ b.1 from pullback.lift_snd _ _ _])
  have hx_pt0 : x_pb default = x₀ := Scheme.fromSpecResidueField_apply x₀ default
  have hx₀_rg : x₀ ∈ rgDomR L b := by rw [← hx_pt0]; change (x_pb ≫ rightGraph b) default ∈ L.leftShear.source; rw [← hx_rg, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ← hu₀_eq]; exact u₀.2
  let x_rg := opensLift (rgDomR L b) x_pb (fun k ↦ by rw [Subsingleton.elim k default, hx_pt0]; exact hx₀_rg); let b_Ub := opensLift Ub b_K (fun k ↦ by rw [Subsingleton.elim k default]; exact hu₀_eq ▸ u₀.2)
  have hr : Set.range ((b_Ub ≫ Ub.ι ≫ leftGraph (X := X_K) ⟨x_K, hx_K⟩) ≫ πXX) ⊆ Set.range L.mulDom.ι := by
    rintro _ ⟨k, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim k default, ← Category.assoc b_Ub, opensLift_ι, Category.assoc b_K, hx_rg]
    exact L.leftShear_le (show x_pb default ∈ rgDomR L b from hx_pt0.symm ▸ hx₀_rg)
  have hmul : b_Ub ≫ lm.hom ≫ Vb.ι ≫ πX = x_rg ≫ rgMapR L b := by
    rw [leftMulIso_mul L s x_K hx_K b_Ub hr]; dsimp only [rgMapR]; simp only [← Category.assoc]; congr 1
    rw [← cancel_mono L.mulDom.ι, IsOpenImmersion.lift_fac]; simp only [Category.assoc, Scheme.homOfLE_ι, opensLift_ι]
    rw [← Category.assoc b_Ub, opensLift_ι, hx_rg, ← Category.assoc x_rg, opensLift_ι]
  have hcomp : (b_Ub ≫ lm.hom ≫ Vb.ι) ≫ leftGraph (X := X_K) ⟨y_K, hy_K⟩ ≫ πXX = (x_rg ≫ rgMapR L b) ≫ leftGraph y := by
    have hv_over : b_Ub ≫ lm.hom ≫ Vb.ι ≫ X_K.hom = 𝟙 _ := by rw [leftMulIso_over L s x_K hx_K, ← Category.assoc, opensLift_ι, hb_K]
    apply pullback.hom_ext
    · rw [show pullback.fst X.hom X.hom = prodFst X from rfl, Category.assoc, Category.assoc, Category.assoc, Category.assoc, pbπXX_fst, reassoc_of% (show leftGraph (X := X_K) ⟨y_K, hy_K⟩ ≫ prodFst X_K = X_K.hom ≫ y_K from pullback.lift_fst _ _ _), reassoc_of% hv_over, pbSec_πX, Category.assoc, Category.assoc (x_rg ≫ _), show leftGraph y ≫ prodFst X = X.hom ≫ y.1 from pullback.lift_fst _ _ _, ← Category.assoc (x_rg ≫ _), Category.assoc x_rg, rgMapR_over, ← Category.assoc x_rg, opensLift_ι]; rfl
    · rw [show pullback.snd X.hom X.hom = prodSnd X from rfl, Category.assoc, Category.assoc, Category.assoc, Category.assoc, pbπXX_snd, reassoc_of% (show leftGraph (X := X_K) ⟨y_K, hy_K⟩ ≫ prodSnd X_K = 𝟙 _ from pullback.lift_snd _ _ _), Category.assoc, show leftGraph y ≫ prodSnd X = 𝟙 _ from pullback.lift_snd _ _ _, Category.comp_id, hmul]
  have hb_Ub_pt : b_Ub default = u₀ := Ub.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, opensLift_ι]; exact hu₀_eq.symm)
  have hx_pt : x_rg default = ⟨x₀, hx₀_rg⟩ := (rgDomR L b).ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, opensLift_ι]; exact hx_pt0)
  refine ⟨(b, y), ⟨⟨x₀, hx₀_rg⟩, ?_, rfl⟩⟩; change leftGraph y (rgMapR L b ⟨x₀, hx₀_rg⟩) ∈ invPairDomR L; rw [← hx_pt]
  change ((x_rg ≫ rgMapR L b) ≫ leftGraph y) default ∈ invPairDomR L; rw [← hcomp, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hb_Ub_pt]; exact hu₀_Uw

lemma iSup_invDomL_eq_top [Smooth X.hom] (L : StrictBirationalGroupLaw X) (hDense : HasFiberwiseDenseSections X) :
    (⨆ q : OverSection X × OverSection X, invDomL L q.1 q.2) = ⊤ := by
  refine eq_top_iff.2 fun x₀ _ ↦ Opens.mem_iSup.2 ?_
  let x_pb := X.left.fromSpecResidueField x₀; let s := x_pb ≫ X.hom; let X_K := pbScheme X s; let πX := pbπX X s; let πXX := pbπXX X s
  have : Smooth X_K.hom := inferInstanceAs (Smooth (pullback.snd X.hom s)); let x_K := pbSec X x_pb (rfl : x_pb ≫ X.hom = s); have hx_K : x_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _
  let W := πXX ⁻¹ᵁ invPairDomL L; have hW_d : Dense W.carrier := dense_pbXX_preimage s (X.hom x₀) (X.hom.residueFieldMap x₀) (X.hom.SpecMap_residueFieldMap_fromSpecResidueField x₀) (isSDense_invPairDomL L)
  obtain ⟨w, _, hwW⟩ := hW_d.inter_open_nonempty _ isOpen_univ ⟨(pullback.lift x_K x_K (by rw [hx_K])) default, trivial⟩
  have : UniversallyOpen (prodSnd X_K) := inferInstanceAs (UniversallyOpen (pullback.snd X_K.hom X_K.hom))
  obtain ⟨z, w', hw'W, hw'z⟩ := exists_section_of_nonempty_fiberBaseChange X hDense X.hom x₀ ⟨prodSnd X_K '' W.carrier, (prodSnd X_K).isOpenMap _ W.isOpen⟩ ⟨⟨prodSnd X_K w, w, hwW, rfl⟩⟩
  let z_K := pbSec X (s ≫ z.1) (by rw [Category.assoc, z.2, Category.comp_id]); have hz_K : z_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _
  obtain ⟨w₀, hw₀⟩ : w' ∈ Set.range (rightGraph (X := X_K) ⟨z_K, hz_K⟩) := by rw [range_rightGraph_fiber]; exact hw'z
  let U_v := rightGraph (X := X_K) ⟨z_K, hz_K⟩ ⁻¹ᵁ W
  obtain ⟨v, hv_Uv, hv_Vc⟩ := (dense_rightGraph_pb s x_K hx_K L.rightXDense_rightShear_target).inter_open_nonempty U_v.carrier U_v.isOpen ⟨w₀, show rightGraph (X := X_K) ⟨z_K, hz_K⟩ w₀ ∈ W from hw₀.symm ▸ hw'W⟩
  let rs := pbOpensIso X s L.rightShear.iso L.rightShear.over; let Uc := rightGraph (X := X_K) ⟨x_K, hx_K⟩ ⁻¹ᵁ (πXX ⁻¹ᵁ L.rightShear.source)
  let p₀ : (πXX ⁻¹ᵁ L.rightShear.target).toScheme := ⟨rightGraph (X := X_K) ⟨x_K, hx_K⟩ v, hv_Vc⟩; let q₀ := rs.inv p₀
  have hrs_hom_q₀ : rs.hom q₀ = p₀ := by dsimp only [q₀]; rw [← Scheme.Hom.comp_apply, rs.inv_hom_id]; rfl
  have hrs_snd : rs.hom ≫ (πXX ⁻¹ᵁ L.rightShear.target).ι ≫ prodSnd X_K = (πXX ⁻¹ᵁ L.rightShear.source).ι ≫ prodSnd X_K := pullback.hom_ext
    (by simp only [Category.assoc, show prodSnd X_K ≫ pbπX X s = pbπXX X s ≫ prodSnd X from (pbπXX_snd X s).symm]
        simp only [← Category.assoc]; rw [Category.assoc rs.hom, pbOpensIso_hom_πXX X s L.rightShear.iso L.rightShear.over]
        simp only [Category.assoc, L.rightShear_snd, IsOpenImmersion.lift_fac_assoc]; rfl)
    (by change _ ≫ _ ≫ (snd X_K X_K).left ≫ X_K.hom = _ ≫ (snd X_K X_K).left ≫ X_K.hom; simp only [Over.w]; exact pbOpensIso_hom_over X s L.rightShear.iso L.rightShear.over)
  have hq₀_snd : prodSnd X_K q₀.1 = x_K default := by
    have hpt := congrArg (fun (φ : (πXX ⁻¹ᵁ L.rightShear.source).toScheme ⟶ X_K.left) ↦ φ q₀) hrs_snd
    change prodSnd X_K (rs.hom q₀).1 = prodSnd X_K q₀.1 at hpt; rw [hrs_hom_q₀] at hpt; rw [← hpt]
    change (rightGraph (X := X_K) ⟨x_K, hx_K⟩ ≫ prodSnd X_K) v = _; rw [show rightGraph (X := X_K) ⟨x_K, hx_K⟩ ≫ prodSnd X_K = X_K.hom ≫ x_K from pullback.lift_snd _ _ _]
    change x_K (X_K.hom v) = x_K default; rw [Subsingleton.elim (X_K.hom v) default]
  obtain ⟨c₀, hc₀⟩ : q₀.1 ∈ Set.range (rightGraph (X := X_K) ⟨x_K, hx_K⟩) := by rw [range_rightGraph_fiber]; exact hq₀_snd
  let resUc := opensLift (πXX ⁻¹ᵁ L.rightShear.source) (Uc.ι ≫ rightGraph (X := X_K) ⟨x_K, hx_K⟩) (fun u ↦ show (Uc.ι ≫ rightGraph (X := X_K) ⟨x_K, hx_K⟩) u ∈ πXX ⁻¹ᵁ L.rightShear.source from u.2)
  let mapUc := resUc ≫ rs.hom ≫ (πXX ⁻¹ᵁ L.rightShear.target).ι ≫ prodFst X_K; let V_c : X_K.left.Opens := Uc.ι ''ᵁ (mapUc ⁻¹ᵁ U_v)
  have hVc_ne : Nonempty V_c := by
    have hc₀_Uc : c₀ ∈ Uc := show rightGraph (X := X_K) ⟨x_K, hx_K⟩ c₀ ∈ πXX ⁻¹ᵁ L.rightShear.source from hc₀.symm ▸ q₀.2
    have hres_pt : resUc (⟨c₀, hc₀_Uc⟩ : Uc.toScheme) = q₀ := (πXX ⁻¹ᵁ L.rightShear.source).ι.isOpenEmbedding.injective (by change (resUc ≫ (πXX ⁻¹ᵁ L.rightShear.source).ι) _ = _; rw [opensLift_ι]; exact hc₀)
    refine ⟨⟨c₀, (⟨c₀, hc₀_Uc⟩ : Uc.toScheme), ?_, rfl⟩⟩; change prodFst X_K (rs.hom (resUc (⟨c₀, hc₀_Uc⟩ : Uc.toScheme))).1 ∈ U_v; rw [hres_pt, hrs_hom_q₀]
    change (rightGraph (X := X_K) ⟨x_K, hx_K⟩ ≫ prodFst X_K) v ∈ U_v; rw [show rightGraph (X := X_K) ⟨x_K, hx_K⟩ ≫ prodFst X_K = 𝟙 _ from pullback.lift_fst _ _ _]; exact hv_Uv
  obtain ⟨c, hc_mem⟩ := exists_section_of_nonempty_fiberBaseChange X hDense X.hom x₀ V_c hVc_ne
  let c_K := pbSec X (x_pb ≫ X.hom ≫ c.1) (by rw [Category.assoc, Category.assoc, c.2, Category.comp_id]); have hc_K : c_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _
  obtain ⟨u₀, hu₀_Uv, hu₀_eq⟩ := show c_K default ∈ V_c from hc_mem
  have hx_lg : c_K ≫ rightGraph (X := X_K) ⟨x_K, hx_K⟩ ≫ πXX = x_pb ≫ leftGraph c := pullback.hom_ext
    (by rw [show pullback.fst X.hom X.hom = prodFst X from rfl, Category.assoc, Category.assoc, pbπXX_fst, reassoc_of% (show rightGraph (X := X_K) ⟨x_K, hx_K⟩ ≫ prodFst X_K = 𝟙 _ from pullback.lift_fst _ _ _), pbSec_πX, Category.assoc, show leftGraph c ≫ prodFst X = X.hom ≫ c.1 from pullback.lift_fst _ _ _])
    (by rw [show pullback.snd X.hom X.hom = prodSnd X from rfl, Category.assoc, Category.assoc, pbπXX_snd, reassoc_of% (show rightGraph (X := X_K) ⟨x_K, hx_K⟩ ≫ prodSnd X_K = X_K.hom ≫ x_K from pullback.lift_snd _ _ _), Category.assoc, reassoc_of% hc_K, pbSec_πX, show leftGraph c ≫ prodSnd X = 𝟙 _ from pullback.lift_snd _ _ _, Category.comp_id])
  have hx_pt0 : x_pb default = x₀ := Scheme.fromSpecResidueField_apply x₀ default
  have hx₀_lg : x₀ ∈ rgDomL L c := by rw [← hx_pt0]; change (x_pb ≫ leftGraph c) default ∈ L.rightShear.source; rw [← hx_lg, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ← hu₀_eq]; exact u₀.2
  let x_rg := opensLift (rgDomL L c) x_pb (fun k ↦ by rw [Subsingleton.elim k default, hx_pt0]; exact hx₀_lg); let c_Uc := opensLift Uc c_K (fun k ↦ by rw [Subsingleton.elim k default]; exact hu₀_eq ▸ u₀.2)
  have hmul : c_Uc ≫ mapUc ≫ πX = x_rg ≫ rgMapL L c := by
    have hrs_fst := pbOpensIso_hom_πXX X s L.rightShear.iso L.rightShear.over
    dsimp only [mapUc, rgMapL, πX]; simp only [Category.assoc]; rw [← pbπXX_fst, reassoc_of% hrs_fst, L.rightShear_fst]
    simp only [← Category.assoc]; congr 2; rw [← cancel_mono L.rightShear.source.ι]
    simp only [Category.assoc, IsOpenImmersion.lift_fac, opensLift_ι]
    rw [reassoc_of% (show resUc ≫ (pbπXX X s ⁻¹ᵁ L.rightShear.source).ι = Uc.ι ≫ rightGraph ⟨x_K, hx_K⟩ from opensLift_ι _ _ _), reassoc_of% (show c_Uc ≫ Uc.ι = c_K from opensLift_ι _ _ _), reassoc_of% (show x_rg ≫ (rgDomL L c).ι = x_pb from opensLift_ι _ _ _)]; exact hx_lg
  have hcomp : (c_Uc ≫ mapUc) ≫ rightGraph (X := X_K) ⟨z_K, hz_K⟩ ≫ πXX = (x_rg ≫ rgMapL L c) ≫ rightGraph z := by
    have hv_over : c_Uc ≫ mapUc ≫ X_K.hom = 𝟙 _ := by
      dsimp only [mapUc]; rw [Category.assoc, Category.assoc, Category.assoc, Over.w (fst X_K X_K), pbOpensIso_hom_over, ← Category.assoc resUc, opensLift_ι]; simp only [Category.assoc]
      rw [reassoc_of% (show c_Uc ≫ Uc.ι = c_K from opensLift_ι _ _ _), ← Over.w (snd X_K X_K), reassoc_of% (show rightGraph (X := X_K) ⟨x_K, hx_K⟩ ≫ prodSnd X_K = X_K.hom ≫ x_K from pullback.lift_snd _ _ _), reassoc_of% hc_K, hx_K]
    apply pullback.hom_ext
    · rw [show pullback.fst X.hom X.hom = prodFst X from rfl, Category.assoc (c_Uc ≫ mapUc), Category.assoc (rightGraph _), pbπXX_fst, reassoc_of% (show rightGraph (X := X_K) ⟨z_K, hz_K⟩ ≫ prodFst X_K = 𝟙 _ from pullback.lift_fst _ _ _), Category.assoc (x_rg ≫ _), show rightGraph z ≫ prodFst X = 𝟙 _ from pullback.lift_fst _ _ _, Category.comp_id, show pbπX X s = πX from rfl, Category.assoc c_Uc, hmul]
    · rw [show pullback.snd X.hom X.hom = prodSnd X from rfl, Category.assoc (c_Uc ≫ mapUc), Category.assoc (rightGraph _), pbπXX_snd, reassoc_of% (show rightGraph (X := X_K) ⟨z_K, hz_K⟩ ≫ prodSnd X_K = X_K.hom ≫ z_K from pullback.lift_snd _ _ _), Category.assoc c_Uc, reassoc_of% hv_over, pbSec_πX, Category.assoc, Category.assoc (x_rg ≫ _), show rightGraph z ≫ prodSnd X = X.hom ≫ z.1 from pullback.lift_snd _ _ _, ← Category.assoc (x_rg ≫ _), Category.assoc x_rg, rgMapL_over, ← Category.assoc x_rg, opensLift_ι]; rfl
  have hc_Uc_pt : c_Uc default = u₀ := Uc.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, opensLift_ι]; exact hu₀_eq.symm)
  have hx_pt : x_rg default = ⟨x₀, hx₀_lg⟩ := (rgDomL L c).ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, opensLift_ι]; exact hx_pt0)
  refine ⟨(c, z), ⟨⟨x₀, hx₀_lg⟩, ?_, rfl⟩⟩; change rightGraph z (rgMapL L c ⟨x₀, hx₀_lg⟩) ∈ invPairDomL L; rw [← hx_pt]
  have hpt_L : ((x_rg ≫ rgMapL L c) ≫ rightGraph z) default = ((c_Uc ≫ mapUc) ≫ rightGraph (X := X_K) ⟨z_K, hz_K⟩ ≫ πXX) default :=
    congrArg (fun (φ : Spec (X.left.residueField x₀) ⟶ (X ⊗ X).left) ↦ φ default) hcomp.symm
  change ((x_rg ≫ rgMapL L c) ≫ rightGraph z) default ∈ invPairDomL L; rw [hpt_L, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hc_Uc_pt]; exact hu₀_Uv

/-! ### 4. Inverse `inv₀ : X ⟶ T.gluedOver` and global inverse `gluedInv` -/

def inv₀Data [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) :
    { ι : X ⟶ T.gluedOver // T.gmul hDense (T.chartι none) ι = toUnit X ≫ T.gluedOne hDense ∧ T.gmul hDense ι (T.chartι none) = toUnit X ≫ T.gluedOne hDense } := by
  let UR (p : OverSection X × OverSection X) := invDomR L p.1 p.2; let UL (q : OverSection X × OverSection X) := invDomL L q.1 q.2
  have hUR_top : iSup UR = ⊤ := iSup_invDomR_eq_top L hDense; have hUL_top : iSup UL = ⊤ := iSup_invDomL_eq_top L hDense
  let 𝒰R := openCoverOfISup UR hUR_top; let rR (p : OverSection X × OverSection X) := localRightInv T hDense p.1 p.2; let lL (q : OverSection X × OverSection X) := localLeftInv T hDense q.1 q.2
  have hcompat (p₁ p₂ : OverSection X × OverSection X) :
      pullback.fst (UR p₁).ι (UR p₂).ι ≫ (rR p₁).1.left = pullback.snd (UR p₁).ι (UR p₂).ι ≫ (rR p₂).1.left := by
    have hpb := isPullback_opens_inf (UR p₁) (UR p₂); rw [← cancel_epi hpb.isoPullback.hom, hpb.isoPullback_hom_fst_assoc, hpb.isoPullback_hom_snd_assoc]
    let U₁₂ := UR p₁ ⊓ UR p₂; refine (openCoverOfISup (fun q ↦ U₁₂.ι ⁻¹ᵁ UL q) (iSup_preimage_eq_top U₁₂.ι UL hUL_top)).hom_ext _ _ fun q ↦ ?_
    let W := Over.mk (((U₁₂.ι ⁻¹ᵁ UL q).ι ≫ U₁₂.ι) ≫ X.hom)
    let h₁ : W ⟶ Over.mk ((UR p₁).ι ≫ X.hom) := Over.homMk ((U₁₂.ι ⁻¹ᵁ UL q).ι ≫ X.left.homOfLE inf_le_left) (by change _ ≫ (UR p₁).ι ≫ X.hom = _; rw [Category.assoc, Scheme.homOfLE_ι_assoc]; rfl)
    let h₂ : W ⟶ Over.mk ((UR p₂).ι ≫ X.hom) := Over.homMk ((U₁₂.ι ⁻¹ᵁ UL q).ι ≫ X.left.homOfLE inf_le_right) (by change _ ≫ (UR p₂).ι ≫ X.hom = _; rw [Category.assoc, Scheme.homOfLE_ι_assoc]; rfl)
    let hL : W ⟶ Over.mk ((UL q).ι ≫ X.hom) := Over.homMk (opensLift (UL q) ((U₁₂.ι ⁻¹ᵁ UL q).ι ≫ U₁₂.ι) (fun (w : (U₁₂.ι ⁻¹ᵁ UL q).toScheme) ↦ show ((U₁₂.ι ⁻¹ᵁ UL q).ι ≫ U₁₂.ι) w ∈ UL q from w.2)) (by change _ ≫ (UL q).ι ≫ X.hom = _; rw [← Category.assoc, opensLift_ι]; rfl)
    have h12 : h₁ ≫ Over.homMk (invDomR L p₁.1 p₁.2).ι rfl = hL ≫ Over.homMk (invDomL L q.1 q.2).ι rfl := by
      ext1; dsimp only [h₁, hL]; simp only [Over.comp_left, Over.homMk_left]; rw [Category.assoc, Scheme.homOfLE_ι, opensLift_ι]
    have h22 : h₂ ≫ Over.homMk (invDomR L p₂.1 p₂.2).ι rfl = hL ≫ Over.homMk (invDomL L q.1 q.2).ι rfl := by
      ext1; dsimp only [h₂, hL]; simp only [Over.comp_left, Over.homMk_left]; rw [Category.assoc, Scheme.homOfLE_ι, opensLift_ι]
    have hr1 : T.gmul hDense (hL ≫ Over.homMk (invDomL L q.1 q.2).ι rfl ≫ T.chartι none) (h₁ ≫ (rR p₁).1) = toUnit W ≫ T.gluedOne hDense := by rw [← Category.assoc hL, ← h12, Category.assoc h₁]; exact (rR p₁).2 h₁
    have hr2 : T.gmul hDense (hL ≫ Over.homMk (invDomL L q.1 q.2).ι rfl ≫ T.chartι none) (h₂ ≫ (rR p₂).1) = toUnit W ≫ T.gluedOne hDense := by rw [← Category.assoc hL, ← h22, Category.assoc h₂]; exact (rR p₂).2 h₂
    have hEq : h₁ ≫ (rR p₁).1 = h₂ ≫ (rR p₂).1 := (T.inv_unique hDense ((lL q).2 hL) hr1).symm.trans (T.inv_unique hDense ((lL q).2 hL) hr2)
    have hL1 : (U₁₂.ι ⁻¹ᵁ UL q).ι ≫ X.left.homOfLE inf_le_left = h₁.left := rfl
    have hL2 : (U₁₂.ι ⁻¹ᵁ UL q).ι ≫ X.left.homOfLE inf_le_right = h₂.left := rfl
    rw [← Category.assoc, ← Category.assoc, hL1, hL2, ← Over.comp_left, ← Over.comp_left, hEq]
  let ι_hom : X.left ⟶ T.gluedOver.left := 𝒰R.glueMorphisms (fun p ↦ (rR p).1.left) hcompat
  let ι : X ⟶ T.gluedOver := Over.homMk ι_hom (𝒰R.hom_ext _ _ fun p ↦ by dsimp only [ι_hom]; rw [𝒰R.ι_glueMorphisms_assoc, Over.w]; rfl)
  have hι_R (p : OverSection X × OverSection X) : Over.homMk (UR p).ι rfl ≫ ι = (rR p).1 := by ext1; exact 𝒰R.ι_glueMorphisms _ hcompat p
  have hright : T.gmul hDense (T.chartι none) ι = toUnit X ≫ T.gluedOne hDense := by
    ext1; refine 𝒰R.hom_ext _ _ fun p ↦ ?_; let hU : Over.mk ((UR p).ι ≫ X.hom) ⟶ X := Over.homMk (UR p).ι rfl
    have hEq : hU ≫ T.gmul hDense (T.chartι none) ι = hU ≫ toUnit X ≫ T.gluedOne hDense := by rw [T.comp_gmul hDense, hι_R p, ← Category.assoc hU, comp_toUnit]; exact (rR p).2 (𝟙 _)
    simpa only [Over.comp_left, hU, Over.homMk_left] using congrArg Over.Hom.left hEq
  have hleft : T.gmul hDense ι (T.chartι none) = toUnit X ≫ T.gluedOne hDense := by
    ext1; refine (openCoverOfISup UL hUL_top).hom_ext _ _ fun q ↦ ?_; let hU : Over.mk ((UL q).ι ≫ X.hom) ⟶ X := Over.homMk (UL q).ι rfl
    have hR : T.gmul hDense (hU ≫ T.chartι none) (hU ≫ ι) = toUnit _ ≫ T.gluedOne hDense := by rw [← T.comp_gmul hDense, hright, ← Category.assoc hU, comp_toUnit]
    have hEq_ι : (lL q).1 = hU ≫ ι := T.inv_unique hDense ((lL q).2 (𝟙 _)) hR
    have hEq : hU ≫ T.gmul hDense ι (T.chartι none) = hU ≫ toUnit X ≫ T.gluedOne hDense := by rw [T.comp_gmul hDense, ← hEq_ι, ← Category.assoc hU, comp_toUnit]; exact (lL q).2 (𝟙 _)
    simpa only [Over.comp_left, hU, Over.homMk_left] using congrArg Over.Hom.left hEq
  exact ⟨ι, hright, hleft⟩

def inv₀ [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) : X ⟶ T.gluedOver := (T.inv₀Data hDense).1
lemma gmul_inv₀ [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) : T.gmul hDense (T.chartι none) (T.inv₀ hDense) = toUnit X ≫ T.gluedOne hDense := (T.inv₀Data hDense).2.1
lemma inv₀_gmul [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) : T.gmul hDense (T.inv₀ hDense) (T.chartι none) = toUnit X ≫ T.gluedOne hDense := (T.inv₀Data hDense).2.2

def gluedInvData [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) :
    { ι : T.gluedOver ⟶ T.gluedOver // T.gmul hDense ι (𝟙 T.gluedOver) = toUnit T.gluedOver ≫ T.gluedOne hDense ∧ T.gmul hDense (𝟙 T.gluedOver) ι = toUnit T.gluedOver ≫ T.gluedOne hDense } := by
  let g : Option (OverSection X) → (X ⟶ T.gluedOver)
    | none => T.inv₀ hDense | some a => T.gmul hDense (T.inv₀ hDense) (toUnit X ≫ secHom a ≫ T.inv₀ hDense)
  have hchart (a : OverSection X) : T.chartι (some a) = T.gmul hDense (toUnit X ≫ secHom a ≫ T.chartι none) (T.chartι none) := by rw [← T.chartι_none_leftMulSec hDense a, T.comp_leftMulSec hDense]
  have hR_α : ∀ α, T.gmul hDense (T.chartι α) (g α) = toUnit X ≫ T.gluedOne hDense
    | none => T.gmul_inv₀ hDense
    | some a => by
      have hA : T.gmul hDense ((toUnit X ≫ secHom a) ≫ T.chartι none) ((toUnit X ≫ secHom a) ≫ T.inv₀ hDense) = toUnit X ≫ T.gluedOne hDense := by rw [← T.comp_gmul hDense, T.gmul_inv₀ hDense, ← Category.assoc, comp_toUnit]
      change T.gmul hDense (T.chartι (some a)) (T.gmul hDense (T.inv₀ hDense) _) = _
      rw [hchart a, T.gmul_assoc hDense, ← T.gmul_assoc hDense (T.chartι none), T.gmul_inv₀ hDense, T.one_gmul hDense]; simpa only [Category.assoc] using hA
  have hL_α : ∀ α, T.gmul hDense (g α) (T.chartι α) = toUnit X ≫ T.gluedOne hDense
    | none => T.inv₀_gmul hDense
    | some a => by
      have hA : T.gmul hDense ((toUnit X ≫ secHom a) ≫ T.inv₀ hDense) ((toUnit X ≫ secHom a) ≫ T.chartι none) = toUnit X ≫ T.gluedOne hDense := by rw [← T.comp_gmul hDense, T.inv₀_gmul hDense, ← Category.assoc, comp_toUnit]
      change T.gmul hDense (T.gmul hDense (T.inv₀ hDense) _) (T.chartι (some a)) = _
      rw [hchart a, T.gmul_assoc hDense, ← T.gmul_assoc hDense _ (toUnit X ≫ secHom a ≫ T.chartι none), show T.gmul hDense (toUnit X ≫ secHom a ≫ T.inv₀ hDense) (toUnit X ≫ secHom a ≫ T.chartι none) = toUnit X ≫ T.gluedOne hDense by simpa only [Category.assoc] using hA, T.one_gmul hDense, T.inv₀_gmul hDense]
  have hg : ∀ α β, (L.transDom α β).ι ≫ (g α).left = (T.iso α β).hom ≫ (L.transDom β α).ι ≫ (g β).left := fun α β ↦ by
    let Z := Over.mk ((L.transDom α β).ι ≫ X.hom); let k₁ : Z ⟶ X := Over.homMk (L.transDom α β).ι rfl
    let k₂ : Z ⟶ X := Over.homMk ((T.iso α β).hom ≫ (L.transDom β α).ι) (by rw [Category.assoc, T.iso_over]; rfl)
    have hc : k₁ ≫ T.chartι α = k₂ ≫ T.chartι β := by ext1; exact T.trans_chartι α β
    have h1 : T.gmul hDense (k₁ ≫ g α) (k₁ ≫ T.chartι α) = toUnit Z ≫ T.gluedOne hDense := by rw [← T.comp_gmul hDense, hL_α α, ← Category.assoc, comp_toUnit]
    have h2 : T.gmul hDense (k₁ ≫ T.chartι α) (k₂ ≫ g β) = toUnit Z ≫ T.gluedOne hDense := by rw [hc, ← T.comp_gmul hDense, hR_α β, ← Category.assoc, comp_toUnit]
    exact congrArg Over.Hom.left (T.inv_unique hDense h1 h2)
  let ι := T.glueHom g hg
  exact ⟨ι, T.gluedOver_hom_ext fun α ↦ by rw [T.comp_gmul hDense, Category.comp_id, T.chartι_glueHom, hL_α α, ← Category.assoc, comp_toUnit],
    T.gluedOver_hom_ext fun α ↦ by rw [T.comp_gmul hDense, Category.comp_id, T.chartι_glueHom, hR_α α, ← Category.assoc, comp_toUnit]⟩

/-- Global inverse morphism `G ⟶ G` over `S`. -/
def gluedInv [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) : T.gluedOver ⟶ T.gluedOver := (T.gluedInvData hDense).1
theorem gluedInv_left_inv [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) : lift (T.gluedInv hDense) (𝟙 T.gluedOver) ≫ T.gluedMul hDense = toUnit T.gluedOver ≫ T.gluedOne hDense := (T.gluedInvData hDense).2.1
theorem gluedInv_right_inv [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) : lift (𝟙 T.gluedOver) (T.gluedInv hDense) ≫ T.gluedMul hDense = toUnit T.gluedOver ≫ T.gluedOne hDense := (T.gluedInvData hDense).2.2

/-! ### 5. `GrpObj` instance and main existence theorem -/

/-- The group object structure on `T.gluedOver` in `Over S`. -/
@[instance_reducible]
def grpObj [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) : GrpObj T.gluedOver where
  one := T.gluedOne hDense; mul := T.gluedMul hDense; one_mul := T.one_gluedMul hDense
  mul_one := T.gluedMul_one hDense; mul_assoc := T.gluedMul_assoc hDense; inv := T.gluedInv hDense
  left_inv := T.gluedInv_left_inv hDense; right_inv := T.gluedInv_right_inv hDense

end TransGlueSystem

/-- **BLR §5.3 Theorem 1:** Every strict `S`-birational group law `L` on a smooth, separated,
reduced, surjective `S`-scheme `X` with fibrewise-dense `S`-sections embeds as an `S`-dense open
into a smooth separated `S`-group scheme `G` (quasi-compact if `X` is) compatibly with `L.mulHom`. -/
theorem exists_grpObj_of_strictBirationalGroupLaw {S : Scheme.{u}} (X : Over S)
    [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [Surjective X.hom]
    (L : StrictBirationalGroupLaw X) (hDense : HasFiberwiseDenseSections X) :
    ∃ (G : Over S) (_ : GrpObj G) (_ : Smooth G.hom) (_ : IsSeparated G.hom)
      (_ : QuasiCompact X.hom → QuasiCompact G.hom) (j : X ⟶ G) (_ : IsOpenImmersion j.left),
      IsSDense G.hom j.left.opensRange ∧
      L.mulDom.ι ≫ (j ⊗ₘ j).left ≫ (MonObj.mul (X := G)).left = L.mulHom ≫ j.left := by
  obtain ⟨T⟩ := L.exists_transGlueSystem hDense
  let : GrpObj T.gluedOver := T.grpObj hDense
  exact ⟨T.gluedOver, inferInstance, inferInstance, inferInstance,
    fun _ ↦ T.quasiCompact_gluedOver hDense, T.chartι none, inferInstance,
    T.isSDense_chartι_opensRange hDense none, T.mulDom_gluedMul hDense⟩

end Lib.AlgebraicGeometry.Neron.Existence.StrictBirationalGroupLaw
