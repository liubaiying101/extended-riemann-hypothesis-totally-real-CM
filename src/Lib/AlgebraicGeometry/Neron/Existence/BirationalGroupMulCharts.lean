module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMulChartsPb
public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupTransHelpers
import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMulChartsInv
import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMulChartsSec
import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMulChartsTarget
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

namespace StrictBirationalGroupLaw

variable {S : Scheme.{u}} {X : Over S}

private def ptLift {Z : Scheme.{u}} {K : CommRingCat.{u}} [Inhabited (Spec K)]
    [Subsingleton (Spec K)] (U : Z.Opens) (p : Spec K ⟶ Z) (hp : p default ∈ U) :
    Spec K ⟶ U.toScheme :=
  IsOpenImmersion.lift U.ι p
    (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim u default]; exact hp)

private lemma ptLift_ι {Z : Scheme.{u}} {K : CommRingCat.{u}} [Inhabited (Spec K)]
    [Subsingleton (Spec K)] (U : Z.Opens) (p : Spec K ⟶ Z) (hp : p default ∈ U) :
    ptLift U p hp ≫ U.ι = p :=
  IsOpenImmersion.lift_fac _ _ _

lemma exists_inv_mul_mem_dense [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (hDense : HasFiberwiseDenseSections X) {T₀ : Scheme.{u}} (t₀ : T₀) (t : T₀ ⟶ S)
    (x₁ : Spec (T₀.residueField t₀) ⟶ (pbScheme X (T₀.fromSpecResidueField t₀ ≫ t)).left)
    (hx₁ : x₁ ≫ (pbScheme X (T₀.fromSpecResidueField t₀ ≫ t)).hom = 𝟙 _)
    (U₁ : (pbScheme X (T₀.fromSpecResidueField t₀ ≫ t)).left.Opens) (hU₁ : Dense U₁.carrier) :
    ∃ (b : OverSection X)
      (hb : (x₁ ≫ pbπX X (T₀.fromSpecResidueField t₀ ≫ t)) default ∈ (L.leftTrans b).target)
      (u₀ : Spec (T₀.residueField t₀) ⟶ (pbScheme X (T₀.fromSpecResidueField t₀ ≫ t)).left)
      (_ : u₀ ≫ (pbScheme X (T₀.fromSpecResidueField t₀ ≫ t)).hom = 𝟙 _),
      u₀ ≫ pbπX X (T₀.fromSpecResidueField t₀ ≫ t) =
        IsOpenImmersion.lift (L.leftTrans b).target.ι
          (x₁ ≫ pbπX X (T₀.fromSpecResidueField t₀ ≫ t))
          (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim u default]; exact hb) ≫
          (L.leftTrans b).iso.inv ≫ (L.leftTrans b).source.ι ∧
      u₀ default ∈ U₁ := by
  let s := T₀.fromSpecResidueField t₀ ≫ t
  let X_K := pbScheme X s; let πX := pbπX X s; let πXX := pbπXX X s
  have : Smooth X_K.hom := inferInstanceAs (Smooth (pullback.snd X.hom s))
  let ls := pbOpensIso X s L.leftShear.iso L.leftShear.over
  have hls_over := pbOpensIso_hom_over X s L.leftShear.iso L.leftShear.over
  have hls_fst := pbOpensIso_hom_fst X s L.leftShear.iso L.leftShear.over L.leftShear_fst
  have hls_inv_over : ls.inv ≫ (πXX ⁻¹ᵁ L.leftShear.source).ι ≫ (X_K ⊗ X_K).hom =
      (πXX ⁻¹ᵁ L.leftShear.target).ι ≫ (X_K ⊗ X_K).hom := by rw [← hls_over, Iso.inv_hom_id_assoc]
  have hls_inv_fst : ls.inv ≫ (πXX ⁻¹ᵁ L.leftShear.source).ι ≫ prodFst X_K =
      (πXX ⁻¹ᵁ L.leftShear.target).ι ≫ prodFst X_K := by rw [← hls_fst, Iso.inv_hom_id_assoc]
  let V₁ := leftInvChartSrc L s x₁ hx₁
  let resV₁ : V₁.toScheme ⟶ (πXX ⁻¹ᵁ L.leftShear.target).toScheme := leftInvChartRes L s x₁ hx₁
  have hresV₁_ι : resV₁ ≫ (πXX ⁻¹ᵁ L.leftShear.target).ι = V₁.ι ≫ rightGraph (X := X_K) ⟨x₁, hx₁⟩ :=
    IsOpenImmersion.lift_fac _ _ _
  let ψ : V₁.toScheme ⟶ X_K.left := leftInvChartMap L s x₁ hx₁
  have hψ_over : ψ ≫ X_K.hom = V₁.ι ≫ X_K.hom := by
    dsimp only [ψ, leftInvChartMap]; simp only [Category.assoc]
    rw [Over.w (snd X_K X_K), hls_inv_over, ← Category.assoc, hresV₁_ι, Category.assoc, ← Over.w (fst X_K X_K),
      reassoc_of% (show rightGraph (X := X_K) ⟨x₁, hx₁⟩ ≫ prodFst X_K = 𝟙 _ from pullback.lift_fst _ _ _)]
  have hψ_U₁_ne : Nonempty (ψ ⁻¹ᵁ U₁) :=
    exists_inv_mul_mem_dense_nonempty L s (t t₀) (t.residueFieldMap t₀)
      (t.SpecMap_residueFieldMap_fromSpecResidueField t₀) x₁ hx₁ U₁ hU₁
  obtain ⟨b, hb_mem⟩ := exists_section_of_nonempty_fiberBaseChange X hDense t t₀
    (V₁.ι ''ᵁ (ψ ⁻¹ᵁ U₁)) ⟨⟨V₁.ι hψ_U₁_ne.some.1, hψ_U₁_ne.some.1, hψ_U₁_ne.some.2, rfl⟩⟩
  let b_K := pbSec X (s ≫ b.1) (by rw [Category.assoc, b.2, Category.comp_id])
  have hb_K : b_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _
  let b_K0 : Spec (T₀.residueField t₀) ⟶ (pbScheme X (T₀.fromSpecResidueField t₀ ≫ t)).left :=
    pullback.lift (T₀.fromSpecResidueField t₀ ≫ t ≫ b.1) (𝟙 _) (by simp [Category.assoc, b.2])
  have hb_K_eq : b_K = b_K0 := by
    dsimp only [b_K, b_K0, s]; apply pullback.hom_ext <;> simp [Category.assoc]
  obtain ⟨u_mem, hu_U₁, hu_eq⟩ := show b_K default ∈ V₁.ι ''ᵁ (ψ ⁻¹ᵁ U₁) from hb_K_eq ▸ hb_mem
  have hb_V₁ : b_K default ∈ V₁ := hu_eq ▸ u_mem.2
  let b_V₁ := ptLift V₁ b_K hb_V₁
  have hb_V₁_ι : b_V₁ ≫ V₁.ι = b_K := ptLift_ι _ _ _
  let u₀ : Spec (T₀.residueField t₀) ⟶ X_K.left := b_V₁ ≫ ψ
  have hu₀ : u₀ ≫ X_K.hom = 𝟙 _ := by dsimp only [u₀]; rw [Category.assoc, hψ_over, ← Category.assoc, hb_V₁_ι, hb_K]
  have hu₀_U₁ : u₀ default ∈ U₁ := by
    have hb_V₁_pt : b_V₁ default = u_mem :=
      V₁.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hb_V₁_ι]; exact hu_eq.symm)
    change ψ (b_V₁ default) ∈ U₁; rw [hb_V₁_pt]; exact hu_U₁
  have hb_tgt : (x₁ ≫ πX) default ∈ (L.leftTrans b).target := by
    rw [L.leftTrans_target]
    have hrg_lg : b_K ≫ rightGraph (X := X_K) ⟨x₁, hx₁⟩ ≫ πXX = (x₁ ≫ πX) ≫ leftGraph b := by
      apply pullback.hom_ext
      · rw [show pullback.fst X.hom X.hom = prodFst X from rfl, Category.assoc, Category.assoc, pbπXX_fst,
          reassoc_of% (show rightGraph (X := X_K) ⟨x₁, hx₁⟩ ≫ prodFst X_K = 𝟙 _ from pullback.lift_fst _ _ _),
          pbSec_πX, Category.assoc (x₁ ≫ πX),
          show leftGraph b ≫ prodFst X = X.hom ≫ b.1 from pullback.lift_fst _ _ _,
          ← Category.assoc (x₁ ≫ πX), Category.assoc x₁, pullback.condition,
          show pullback.snd X.hom s = X_K.hom from rfl, ← Category.assoc, hx₁, Category.id_comp]
      · rw [show pullback.snd X.hom X.hom = prodSnd X from rfl, Category.assoc, Category.assoc, pbπXX_snd,
          reassoc_of% (show rightGraph (X := X_K) ⟨x₁, hx₁⟩ ≫ prodSnd X_K = X_K.hom ≫ x₁ from pullback.lift_snd _ _ _),
          Category.assoc, reassoc_of% hb_K,
          show leftGraph b ≫ prodSnd X = 𝟙 _ from pullback.lift_snd _ _ _, Category.comp_id]
    change ((x₁ ≫ πX) ≫ leftGraph b) default ∈ L.leftShear.target
    rw [← hrg_lg, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]; exact hb_V₁
  let x₁_lt := ptLift (L.leftTrans b).target (x₁ ≫ πX) hb_tgt
  have hu₀_eq : u₀ ≫ πX = x₁_lt ≫ (L.leftTrans b).iso.inv ≫ (L.leftTrans b).source.ι := by
    let q_ls := IsOpenImmersion.lift L.leftShear.source.ι ((πXX ⁻¹ᵁ L.leftShear.source).ι ≫ πXX)
      (preimage_range_subset πXX L.leftShear.source)
    have hq_ls : q_ls ≫ L.leftShear.source.ι = (πXX ⁻¹ᵁ L.leftShear.source).ι ≫ πXX :=
      IsOpenImmersion.lift_fac _ _ _
    let p_ls : Spec (T₀.residueField t₀) ⟶ L.leftShear.source.toScheme := (b_V₁ ≫ resV₁ ≫ ls.inv) ≫ q_ls
    have hp_ls_ι : p_ls ≫ L.leftShear.source.ι =
        (b_V₁ ≫ resV₁ ≫ ls.inv) ≫ (πXX ⁻¹ᵁ L.leftShear.source).ι ≫ πXX := by
      dsimp only [p_ls]; rw [Category.assoc, hq_ls]
    have hp_ls_snd : p_ls ≫ L.leftShear.source.ι ≫ prodSnd X = u₀ ≫ πX := by
      rw [← Category.assoc p_ls, hp_ls_ι]; simp only [Category.assoc]; rw [pbπXX_snd]; rfl
    have hp_ls_fst : p_ls ≫ L.leftShear.source.ι ≫ prodFst X = s ≫ b.1 := by
      rw [← Category.assoc p_ls, hp_ls_ι]; simp only [Category.assoc]
      rw [pbπXX_fst, ← Category.assoc _ (prodFst _), ← Category.assoc ls.inv, hls_inv_fst, Category.assoc,
        ← Category.assoc resV₁, hresV₁_ι, Category.assoc V₁.ι,
        reassoc_of% (show rightGraph (X := X_K) ⟨x₁, hx₁⟩ ≫ prodFst X_K = 𝟙 _ from pullback.lift_fst _ _ _),
        ← Category.assoc b_V₁, hb_V₁_ι, pbSec_πX]
    have hu₀_lg : (u₀ ≫ πX) ≫ leftGraph b = p_ls ≫ L.leftShear.source.ι := by
      apply pullback.hom_ext
      · rw [show pullback.fst X.hom X.hom = prodFst X from rfl, Category.assoc (u₀ ≫ πX),
          show leftGraph b ≫ prodFst X = X.hom ≫ b.1 from pullback.lift_fst _ _ _,
          Category.assoc p_ls, hp_ls_fst, Category.assoc u₀, ← Category.assoc πX, pullback.condition,
          show pullback.snd X.hom s = X_K.hom from rfl, ← Category.assoc u₀, reassoc_of% hu₀]
      · rw [show pullback.snd X.hom X.hom = prodSnd X from rfl, Category.assoc (u₀ ≫ πX),
          show leftGraph b ≫ prodSnd X = 𝟙 _ from pullback.lift_snd _ _ _, Category.comp_id,
          Category.assoc p_ls, hp_ls_snd]
    have hu₀_lt : (u₀ ≫ πX) default ∈ (L.leftTrans b).source := by
      rw [L.leftTrans_source]; change ((u₀ ≫ πX) ≫ leftGraph b) default ∈ L.leftShear.source
      rw [hu₀_lg]; exact (p_ls default).2
    let u₀_lt := ptLift (L.leftTrans b).source (u₀ ≫ πX) hu₀_lt
    have hu₀_lt_ι : u₀_lt ≫ (L.leftTrans b).source.ι = u₀ ≫ πX := ptLift_ι _ _ _
    obtain ⟨hrL, hmulL⟩ := L.leftTrans_eq_mul b
    have hmul_eq : u₀_lt ≫ (L.leftTrans b).iso.hom ≫ (L.leftTrans b).target.ι = x₁ ≫ πX := by
      rw [hmulL]
      have hlift : u₀_lt ≫ IsOpenImmersion.lift L.mulDom.ι ((L.leftTrans b).source.ι ≫ leftGraph b) hrL =
          p_ls ≫ (X ⊗ X).left.homOfLE L.leftShear_le := by
        rw [← cancel_mono L.mulDom.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc u₀_lt,
          hu₀_lt_ι, hu₀_lg, Category.assoc p_ls, Scheme.homOfLE_ι]
      rw [← Category.assoc u₀_lt, hlift, Category.assoc p_ls, ← L.leftShear_snd]
      have hls_lift : q_ls ≫ L.leftShear.iso.hom ≫ L.leftShear.target.ι ≫ prodSnd X =
          ls.hom ≫ (πXX ⁻¹ᵁ L.leftShear.target).ι ≫ πXX ≫ prodSnd X := by
        simpa only [Category.assoc] using
          (congrArg (· ≫ prodSnd X) (pbOpensIso_hom_πXX X s L.leftShear.iso L.leftShear.over)).symm
      dsimp only [p_ls]; simp only [Category.assoc]
      rw [hls_lift, Iso.inv_hom_id_assoc, ← Category.assoc resV₁, hresV₁_ι, pbπXX_snd, Category.assoc V₁.ι,
        reassoc_of% (show rightGraph (X := pbScheme X s) ⟨x₁, hx₁⟩ ≫ prodSnd (pbScheme X s) =
          (pbScheme X s).hom ≫ x₁ from pullback.lift_snd _ _ _),
        ← Category.assoc b_V₁, hb_V₁_ι, reassoc_of% hb_K]
    have hx₁_eq : u₀_lt ≫ (L.leftTrans b).iso.hom = x₁_lt := by
      rw [← cancel_mono (L.leftTrans b).target.ι, Category.assoc, hmul_eq, ptLift_ι]
    rw [← hu₀_lt_ι, ← hx₁_eq, Category.assoc u₀_lt, Iso.hom_inv_id_assoc]
  exact ⟨b, hb_tgt, u₀, hu₀, hu₀_eq, hu₀_U₁⟩

/-- Pre-domain in `X ×_S X` of the `(c, b)` multiplication chart
`(x, y) ↦ (φ_{none, some b}(x · c), φ_{none, some c}(y))`. -/
def mulChartPreDom [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (c b : OverSection X) : (X ⊗ X).left.Opens :=
  (prodFst X ⁻¹ᵁ ((L.rightTrans c).source.ι ''ᵁ
      (((L.rightTrans c).iso.hom ≫ (L.rightTrans c).target.ι) ⁻¹ᵁ L.transDom none (some b)))) ⊓
    (prodSnd X ⁻¹ᵁ L.transDom none (some c))

lemma mulChartPreDom_fst_mem [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (c b : OverSection X) :
    Set.range ((L.mulChartPreDom c b).ι ≫ prodFst X) ⊆ Set.range (L.rightTrans c).source.ι := by
  rintro _ ⟨p, rfl⟩; rw [Scheme.Opens.range_ι]; obtain ⟨u, _, hux⟩ := p.2.1; exact hux ▸ u.2

lemma mulChartPreDom_fst_target_mem [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (c b : OverSection X) :
    Set.range (IsOpenImmersion.lift (L.rightTrans c).source.ι ((L.mulChartPreDom c b).ι ≫ prodFst X)
        (L.mulChartPreDom_fst_mem c b) ≫ (L.rightTrans c).iso.hom ≫ (L.rightTrans c).target.ι) ⊆
      Set.range (L.transDom none (some b)).ι := by
  rintro _ ⟨p, rfl⟩; rw [Scheme.Opens.range_ι]; obtain ⟨u, hu, hux⟩ := p.2.1
  have hlift : IsOpenImmersion.lift (L.rightTrans c).source.ι ((L.mulChartPreDom c b).ι ≫ prodFst X)
      (L.mulChartPreDom_fst_mem c b) p = u :=
    (L.rightTrans c).source.ι.isOpenEmbedding.injective
      (by rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]; exact hux.symm)
  rw [Scheme.Hom.comp_apply, hlift]; exact hu

lemma mulChartPreDom_snd_mem [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (c b : OverSection X) :
    Set.range ((L.mulChartPreDom c b).ι ≫ prodSnd X) ⊆ Set.range (L.transDom none (some c)).ι := by
  rintro _ ⟨p, rfl⟩; rw [Scheme.Opens.range_ι]; exact p.2.2

/-- The `(c, b)` chart map `(x, y) ↦ (φ_{none, some b}(x · c), φ_{none, some c}(y))` on
`mulChartPreDom L c b ⟶ X ×_S X`. -/
def mulChartMap [Smooth X.hom] (L : StrictBirationalGroupLaw X) (T : TransGlueSystem L)
    (c b : OverSection X) : (L.mulChartPreDom c b).toScheme ⟶ (X ⊗ X).left :=
  pullback.lift
    (IsOpenImmersion.lift (L.transDom none (some b)).ι
      (IsOpenImmersion.lift (L.rightTrans c).source.ι ((L.mulChartPreDom c b).ι ≫ prodFst X)
          (L.mulChartPreDom_fst_mem c b) ≫ (L.rightTrans c).iso.hom ≫ (L.rightTrans c).target.ι)
      (L.mulChartPreDom_fst_target_mem c b) ≫ (T.iso none (some b)).hom ≫ (L.transDom (some b) none).ι)
    (IsOpenImmersion.lift (L.transDom none (some c)).ι ((L.mulChartPreDom c b).ι ≫ prodSnd X)
      (L.mulChartPreDom_snd_mem c b) ≫ (T.iso none (some c)).hom ≫ (L.transDom (some c) none).ι)
    (by simp only [Category.assoc, T.iso_over, IsOpenImmersion.lift_fac_assoc, (L.rightTrans c).over]
        rw [Over.w, Over.w])

@[simp]
lemma mulChartMap_fst [Smooth X.hom] (L : StrictBirationalGroupLaw X) (T : TransGlueSystem L)
    (c b : OverSection X) :
    L.mulChartMap T c b ≫ prodFst X =
      IsOpenImmersion.lift (L.transDom none (some b)).ι
        (IsOpenImmersion.lift (L.rightTrans c).source.ι ((L.mulChartPreDom c b).ι ≫ prodFst X)
            (L.mulChartPreDom_fst_mem c b) ≫ (L.rightTrans c).iso.hom ≫ (L.rightTrans c).target.ι)
        (L.mulChartPreDom_fst_target_mem c b) ≫ (T.iso none (some b)).hom ≫ (L.transDom (some b) none).ι :=
  pullback.lift_fst _ _ _

@[simp]
lemma mulChartMap_snd [Smooth X.hom] (L : StrictBirationalGroupLaw X) (T : TransGlueSystem L)
    (c b : OverSection X) :
    L.mulChartMap T c b ≫ prodSnd X =
      IsOpenImmersion.lift (L.transDom none (some c)).ι ((L.mulChartPreDom c b).ι ≫ prodSnd X)
        (L.mulChartPreDom_snd_mem c b) ≫ (T.iso none (some c)).hom ≫ (L.transDom (some c) none).ι :=
  pullback.lift_snd _ _ _

@[simp]
lemma mulChartMap_over [Smooth X.hom] (L : StrictBirationalGroupLaw X) (T : TransGlueSystem L)
    (c b : OverSection X) :
    L.mulChartMap T c b ≫ (X ⊗ X).hom = (L.mulChartPreDom c b).ι ≫ (X ⊗ X).hom := by
  rw [← Over.w (fst X X), ← Category.assoc, mulChartMap_fst, Category.assoc, Category.assoc,
    T.iso_over, IsOpenImmersion.lift_fac_assoc, Category.assoc, Category.assoc,
    (L.rightTrans c).over, IsOpenImmersion.lift_fac_assoc, Category.assoc, Over.w]

/-- The open domain in `X ×_S X` of the `(c, b)` multiplication chart landing in `L.mulDom`. -/
def mulChartDom [Smooth X.hom] (L : StrictBirationalGroupLaw X) (T : TransGlueSystem L)
    (c b : OverSection X) : (X ⊗ X).left.Opens :=
  (L.mulChartPreDom c b).ι ''ᵁ (L.mulChartMap T c b ⁻¹ᵁ L.mulDom)

lemma mulChartDom_le [Smooth X.hom] (L : StrictBirationalGroupLaw X) (T : TransGlueSystem L)
    (c b : OverSection X) : L.mulChartDom T c b ≤ L.mulChartPreDom c b :=
  fun _ ⟨u, _, h⟩ ↦ h ▸ u.2

lemma mulChartDom_range [Smooth X.hom] (L : StrictBirationalGroupLaw X) (T : TransGlueSystem L)
    (c b : OverSection X) :
    Set.range ((X ⊗ X).left.homOfLE (L.mulChartDom_le T c b) ≫ L.mulChartMap T c b) ⊆
      Set.range L.mulDom.ι := by
  rintro _ ⟨p, rfl⟩; rw [Scheme.Opens.range_ι]; obtain ⟨u, hu, hup⟩ := p.2
  have hu' : (X ⊗ X).left.homOfLE (L.mulChartDom_le T c b) p = u :=
    (L.mulChartPreDom c b).ι.isOpenEmbedding.injective
      (by rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact hup.symm)
  rw [Scheme.Hom.comp_apply, hu']; exact hu

/-- **Multiplication chart covering lemma (BLR §5.2 Lemma 2):** the open domains
`mulChartDom L T c b` cover all of `X ×_S X`. -/
theorem iSup_mulChartDom_eq_top [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) (T : TransGlueSystem L)
    (hDense : HasFiberwiseDenseSections X) :
    (⨆ (c : OverSection X) (b : OverSection X), L.mulChartDom T c b) = ⊤ := by
  refine eq_top_iff.2 fun p _ ↦ ?_; rw [Opens.mem_iSup]
  let T₀ := (X ⊗ X).left; let t := (X ⊗ X).hom; let s := T₀.fromSpecResidueField p ≫ t
  let X_K := pbScheme X s; let πX := pbπX X s; let πXX := pbπXX X s
  let x_pb : Spec (T₀.residueField p) ⟶ X.left := T₀.fromSpecResidueField p ≫ prodFst X
  let y_pb : Spec (T₀.residueField p) ⟶ X.left := T₀.fromSpecResidueField p ≫ prodSnd X
  have hx_pb : x_pb ≫ X.hom = s := by dsimp only [x_pb, s]; rw [Category.assoc, Over.w]
  have hy_pb : y_pb ≫ X.hom = s := by dsimp only [y_pb, s]; rw [Category.assoc, Over.w]
  have hx_pb_pt : x_pb default = prodFst X p := by dsimp only [x_pb]; rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  have hy_pb_pt : y_pb default = prodSnd X p := by dsimp only [y_pb]; rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  let x_K := pbSec X x_pb hx_pb; let y_K := pbSec X y_pb hy_pb
  have hx_K : x_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _; have hy_K : y_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _
  let V_c := leftGraph (X := X_K) ⟨x_K, hx_K⟩ ⁻¹ᵁ (πXX ⁻¹ᵁ L.rightShear.source)
  have hVc_ne : Nonempty V_c :=
    let ⟨v, hv⟩ := (dense_leftGraph_pb s x_K hx_K L.leftXDense_rightShear_source).inter_open_nonempty _
      isOpen_univ ⟨x_K default, trivial⟩; ⟨⟨v, hv.2⟩⟩
  obtain ⟨c, z_c, hc_mem, hy_mem⟩ := exists_c_z_of_sections L hDense p t y_K hy_K V_c hVc_ne
  let c_K := pbSec X (s ≫ c.1) (by rw [Category.assoc, c.2, Category.comp_id])
  have hc_K : c_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _
  have hp_fst_rt : prodFst X p ∈ (L.rightTrans c).source := by
    rw [L.rightTrans_source]
    have hx_rg : c_K ≫ leftGraph (X := X_K) ⟨x_K, hx_K⟩ ≫ πXX = x_pb ≫ rightGraph c := by
      apply pullback.hom_ext
      · rw [show pullback.fst X.hom X.hom = prodFst X from rfl, Category.assoc, Category.assoc, pbπXX_fst,
          reassoc_of% (show leftGraph (X := X_K) ⟨x_K, hx_K⟩ ≫ prodFst X_K = X_K.hom ≫ x_K from pullback.lift_fst _ _ _),
          Category.assoc, reassoc_of% hc_K, pbSec_πX, Category.assoc,
          show rightGraph c ≫ prodFst X = 𝟙 _ from pullback.lift_fst _ _ _, Category.comp_id]
      · rw [show pullback.snd X.hom X.hom = prodSnd X from rfl, Category.assoc, Category.assoc, pbπXX_snd,
          reassoc_of% (show leftGraph (X := X_K) ⟨x_K, hx_K⟩ ≫ prodSnd X_K = 𝟙 _ from pullback.lift_snd _ _ _),
          pbSec_πX, Category.assoc x_pb,
          show rightGraph c ≫ prodSnd X = X.hom ≫ c.1 from pullback.lift_snd _ _ _, reassoc_of% hx_pb]
    rw [← hx_pb_pt]; change (x_pb ≫ rightGraph c) default ∈ L.rightShear.source
    rw [← hx_rg, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]; exact hc_mem
  have hp_snd_dom : prodSnd X p ∈ L.transDom none (some c) :=
    Opens.mem_iSup.2 ⟨z_c, (show (y_K ≫ πX) default = prodSnd X p by rw [pbSec_πX, hy_pb_pt]) ▸ hy_mem⟩
  let x_rt := ptLift (L.rightTrans c).source x_pb (hx_pb_pt.symm ▸ hp_fst_rt)
  have hx_rt : x_rt ≫ (L.rightTrans c).source.ι = x_pb := ptLift_ι _ _ _
  let x₁_X : Spec (T₀.residueField p) ⟶ X.left := x_rt ≫ (L.rightTrans c).iso.hom ≫ (L.rightTrans c).target.ι
  have hx₁_X : x₁_X ≫ X.hom = s := by dsimp only [x₁_X]; rw [Category.assoc, Category.assoc, (L.rightTrans c).over, ← Category.assoc, hx_rt, hx_pb]
  let y_dom := ptLift (L.transDom none (some c)) y_pb (hy_pb_pt.symm ▸ hp_snd_dom)
  have hy_dom : y_dom ≫ (L.transDom none (some c)).ι = y_pb := ptLift_ι _ _ _
  let y₁_X : Spec (T₀.residueField p) ⟶ X.left := y_dom ≫ (T.iso none (some c)).hom ≫ (L.transDom (some c) none).ι
  have hy₁_X : y₁_X ≫ X.hom = s := by dsimp only [y₁_X]; rw [Category.assoc, Category.assoc, T.iso_over, ← Category.assoc, hy_dom, hy_pb]
  let x₁_K := pbSec X x₁_X hx₁_X; let y₁_K := pbSec X y₁_X hy₁_X
  have hx₁_K : x₁_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _; have hy₁_K : y₁_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _
  let U₁ := rightGraph (X := X_K) ⟨y₁_K, hy₁_K⟩ ⁻¹ᵁ (πXX ⁻¹ᵁ L.mulDom)
  obtain ⟨b, hx₁_tgt, u₀, hu₀, hu₀_eq, hu₀_U₁⟩ :=
    exists_inv_mul_mem_dense L hDense p t x₁_K hx₁_K U₁ (dense_rightGraph_pb s y₁_K hy₁_K L.rightXDense_mulDom)
  obtain ⟨z_b, hx₁_tr⟩ := exists_z_of_leftTrans_target L hDense p t x₁_K hx₁_K b hx₁_tgt
  have hx₁_dom : x₁_X default ∈ L.transDom none (some b) :=
    Opens.mem_iSup.2 ⟨z_b, (show (x₁_K ≫ πX) default = x₁_X default by rw [pbSec_πX]) ▸ hx₁_tr⟩
  have hx_pt_rt : ((L.rightTrans c).iso.hom ≫ (L.rightTrans c).target.ι) ⟨prodFst X p, hp_fst_rt⟩ = x₁_X default := by
    have hx_rt_pt : x_rt default = ⟨prodFst X p, hp_fst_rt⟩ :=
      (L.rightTrans c).source.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hx_rt, hx_pb_pt]; rfl)
    dsimp only [x₁_X]; rw [Scheme.Hom.comp_apply, hx_rt_pt]
  have hp_pre : p ∈ L.mulChartPreDom c b := by
    refine ⟨⟨⟨prodFst X p, hp_fst_rt⟩, ?_, rfl⟩, hp_snd_dom⟩
    change ((L.rightTrans c).iso.hom ≫ (L.rightTrans c).target.ι) ⟨prodFst X p, hp_fst_rt⟩ ∈ L.transDom none (some b)
    rw [hx_pt_rt]; exact hx₁_dom
  refine ⟨c, Opens.mem_iSup.2 ⟨b, ⟨p, hp_pre⟩, ?_, rfl⟩⟩
  let e₁ := compSBirationalIso (L.shiftTrans none z_b) (L.shiftTrans (some b) z_b).symm
  let e₂ := compSBirationalIso (L.optLeftTrans none) (L.optLeftTrans (some b)).symm
  have hx₁_e₁ : x₁_X default ∈ e₁.source := by rw [pbSec_πX] at hx₁_tr; exact hx₁_tr
  have hx₁_e₂ : x₁_X default ∈ e₂.source := by
    dsimp only [e₂]; rw [compSBirationalIso_source]; refine ⟨⟨x₁_X default, trivial⟩, ?_, rfl⟩
    change x₁_X default ∈ (L.leftTrans b).target; rw [← pbSec_πX X x₁_X hx₁_X]; exact hx₁_tgt
  let U := e₁.source ⊓ e₂.source
  have he₂_le : e₂.source ≤ (L.optLeftTrans (some b)).symm.source := fun x hx ↦ by
    dsimp only [e₂] at hx; rw [compSBirationalIso_source] at hx; obtain ⟨u, hu, hux⟩ := hx; exact hux ▸ hu
  have hU_e₂ : U ≤ (L.optLeftTrans (some b)).symm.source := inf_le_right.trans he₂_le
  obtain ⟨hW, hW_dense, hWe₁, hWe₂, heqW⟩ := SRationalMap.mk_eq_iff.mp (L.mk_comp_shiftTrans_symm_eq none (some b) z_b)
  change hW ≤ e₁.source at hWe₁; change hW ≤ e₂.source at hWe₂
  dsimp only [SPartialMap.restrict, SBirationalIso.toPartialMap] at heqW
  have : IsDominant (X.left.homOfLE (le_inf hWe₁ hWe₂ : _ ≤ U)) := isDominant_homOfLE_of_isSDense (le_inf hWe₁ hWe₂) hW_dense
  have he₂_lt : X.left.homOfLE he₂_le ≫ (L.optLeftTrans (some b)).symm.iso.hom ≫
      (L.optLeftTrans (some b)).symm.target.ι = e₂.iso.hom ≫ e₂.target.ι := by
    obtain ⟨h₂₁, h₂₂, heq₂⟩ := compSBirationalIso_spec (L.optLeftTrans none) (L.optLeftTrans (some b)).symm
    have hid : (L.optLeftTrans none).iso.hom ≫ (L.optLeftTrans none).target.ι =
        (L.optLeftTrans none).source.ι := by simp [optLeftTrans, idSBirationalIso]
    have heq₂' : e₂.iso.hom ≫ X.left.homOfLE h₂₂ ≫ (L.optLeftTrans (some b)).symm.iso.inv ≫
        (L.optLeftTrans (some b)).symm.source.ι =
        X.left.homOfLE he₂_le ≫ (L.optLeftTrans (some b)).symm.source.ι := by
      rw [heq₂, hid, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
    have hinv_pre : e₂.iso.hom ≫ X.left.homOfLE h₂₂ ≫ (L.optLeftTrans (some b)).symm.iso.inv =
        X.left.homOfLE he₂_le := by
      rw [← cancel_mono (L.optLeftTrans (some b)).symm.source.ι, Category.assoc, Category.assoc]; exact heq₂'
    have hinv := congrArg (· ≫ (L.optLeftTrans (some b)).symm.iso.hom ≫
      (L.optLeftTrans (some b)).symm.target.ι) hinv_pre
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Scheme.homOfLE_ι] using hinv.symm
  have heqU0 : X.left.homOfLE (inf_le_left : U ≤ e₁.source) ≫ e₁.iso.hom ≫ e₁.target.ι =
      X.left.homOfLE hU_e₂ ≫ (L.optLeftTrans (some b)).symm.iso.hom ≫
        (L.optLeftTrans (some b)).symm.target.ι := by
    refine ext_of_isDominant_of_isSeparated X.hom (by
      simp only [Category.assoc, e₁.over, (L.optLeftTrans (some b)).symm.over, Scheme.homOfLE_ι_assoc]; rfl)
      (X.left.homOfLE (le_inf hWe₁ hWe₂)) ?_
    rw [Scheme.homOfLE_homOfLE_assoc, heqW, ← he₂_lt, Scheme.homOfLE_homOfLE_assoc, Scheme.homOfLE_homOfLE_assoc]
  have hU_e₂' : U ≤ (L.leftTrans b).target := hU_e₂
  have heqU : X.left.homOfLE (inf_le_left : U ≤ e₁.source) ≫ e₁.iso.hom ≫ e₁.target.ι =
      X.left.homOfLE hU_e₂' ≫ (L.leftTrans b).iso.inv ≫ (L.leftTrans b).source.ι := heqU0
  have hx₁_T_eq : ptLift (L.transDom none (some b)) x₁_X hx₁_dom ≫
      (T.iso none (some b)).hom ≫ (L.transDom (some b) none).ι = u₀ ≫ πX := by
    rw [hu₀_eq]
    have h_e₁_le : e₁.source ≤ L.transDom none (some b) :=
      le_iSup (fun y' ↦ (compSBirationalIso (L.shiftTrans none y') (L.shiftTrans (some b) y').symm).source) z_b
    have hx₁_dom_pt : ptLift (L.transDom none (some b)) x₁_X hx₁_dom =
        ptLift e₁.source x₁_X hx₁_e₁ ≫ X.left.homOfLE h_e₁_le := by
      rw [← cancel_mono (L.transDom none (some b)).ι, ptLift_ι, Category.assoc, Scheme.homOfLE_ι, ptLift_ι]
    have h_matches : X.left.homOfLE h_e₁_le ≫ (T.iso none (some b)).hom ≫ (L.transDom (some b) none).ι =
        e₁.iso.hom ≫ e₁.target.ι := T.matches_shift none (some b) z_b
    have hx₁_U_mem : x₁_X default ∈ U := ⟨hx₁_e₁, hx₁_e₂⟩
    have hx₁_U : ptLift e₁.source x₁_X hx₁_e₁ = ptLift U x₁_X hx₁_U_mem ≫
        X.left.homOfLE (inf_le_left : U ≤ e₁.source) := by
      rw [← cancel_mono e₁.source.ι, ptLift_ι, Category.assoc, Scheme.homOfLE_ι, ptLift_ι]
    rw [hx₁_dom_pt, Category.assoc, h_matches, hx₁_U, Category.assoc, heqU, ← Category.assoc]
    congr 1; rw [← cancel_mono (L.leftTrans b).target.ι, Category.assoc, Scheme.homOfLE_ι,
      ptLift_ι, IsOpenImmersion.lift_fac, pbSec_πX]
  let p_pre := ptLift (L.mulChartPreDom c b) (T₀.fromSpecResidueField p) (by rw [Scheme.fromSpecResidueField_apply]; exact hp_pre)
  have hp_pre_ι : p_pre ≫ (L.mulChartPreDom c b).ι = T₀.fromSpecResidueField p := ptLift_ι _ _ _
  have hchart_eq : p_pre ≫ L.mulChartMap T c b = u₀ ≫ rightGraph (X := X_K) ⟨y₁_K, hy₁_K⟩ ≫ πXX := by
    apply pullback.hom_ext
    · rw [show pullback.fst X.hom X.hom = prodFst X from rfl, Category.assoc, Category.assoc, Category.assoc, pbπXX_fst,
        reassoc_of% (show rightGraph (X := X_K) ⟨y₁_K, hy₁_K⟩ ≫ prodFst X_K = 𝟙 _ from pullback.lift_fst _ _ _),
        ← hx₁_T_eq, mulChartMap_fst, ← Category.assoc p_pre]
      congr 1; rw [← cancel_mono (L.transDom none (some b)).ι, ptLift_ι, Category.assoc,
        IsOpenImmersion.lift_fac, ← Category.assoc p_pre]
      congr 1; rw [← cancel_mono (L.rightTrans c).source.ι, Category.assoc, IsOpenImmersion.lift_fac,
        ← Category.assoc p_pre, hp_pre_ι]; exact hx_rt.symm
    · rw [show pullback.snd X.hom X.hom = prodSnd X from rfl, Category.assoc, Category.assoc, Category.assoc, pbπXX_snd,
        reassoc_of% (show rightGraph (X := X_K) ⟨y₁_K, hy₁_K⟩ ≫ prodSnd X_K = X_K.hom ≫ y₁_K from pullback.lift_snd _ _ _),
        ← Category.assoc u₀, hu₀, Category.id_comp, pbSec_πX, mulChartMap_snd, ← Category.assoc p_pre]
      dsimp only [y₁_X]; congr 1
      rw [← cancel_mono (L.transDom none (some c)).ι, ptLift_ι, Category.assoc, IsOpenImmersion.lift_fac,
        ← Category.assoc p_pre, hp_pre_ι]
  have hp_pre_pt : p_pre default = ⟨p, hp_pre⟩ :=
    (L.mulChartPreDom c b).ι.isOpenEmbedding.injective
      (by rw [← Scheme.Hom.comp_apply, hp_pre_ι, Scheme.fromSpecResidueField_apply]; rfl)
  change L.mulChartMap T c b ⟨p, hp_pre⟩ ∈ L.mulDom
  rw [← hp_pre_pt, ← Scheme.Hom.comp_apply, hchart_eq, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact hu₀_U₁

end StrictBirationalGroupLaw

end Lib.AlgebraicGeometry.Neron.Existence
