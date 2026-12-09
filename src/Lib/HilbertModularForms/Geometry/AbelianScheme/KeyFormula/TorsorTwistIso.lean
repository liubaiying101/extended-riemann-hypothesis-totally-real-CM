module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TorsorSplit
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TorsorChar
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard

/-!
# Identification `[2^s]_* 𝒪_{A'} ≅ ⨁_{y ∈ G} 𝒬_y`

Over a connected reduced locally Noetherian base `S'` with split `4^s`-torsion and `ζ_{2^s}`:
combines `exists_torsorEigenbundle_iso_of_pullback_mulBy_trivial` with the geometric-fiber
odd-polarization injectivity condition `hker` and `ParallelogramPow.pullback_mulByOver_transTwistClass`
to identify `[2^s]_* 𝒪_{A'} ≅ ⨁_{y ∈ G} 𝒬_y`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Polynomial
open CartesianMonoidalCategory TauCeti TauCeti.AlgebraicGeometry
open scoped MonoidalCategory MonObj

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

def bcPointEquiv {S' T : Scheme.{0}} (A' : AbelianScheme S') (x' : T ⟶ S')
    (Z : Over T) : (Z ⟶ (A'.baseChange x').toOver) ≃* ((Over.map x').obj Z ⟶ A'.toOver) :=
  TauCeti.GroupScheme.baseChangePointMulEquiv x' (Grp.mk A'.toOver) Z

lemma bcPointEquiv_apply_left {S' T : Scheme.{0}} (A' : AbelianScheme S') (x' : T ⟶ S')
    (Z : Over T) (u : Z ⟶ (A'.baseChange x').toOver) :
    (bcPointEquiv A' x' Z u).left = u.left ≫ pullback.fst A'.toOver.hom x' :=
  TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left x' (Grp.mk A'.toOver) Z u

def mapUnitToUnit {S' T : Scheme.{0}} (x' : T ⟶ S') :
    (Over.map x').obj (𝟙_ (Over T)) ⟶ 𝟙_ (Over S') :=
  Over.homMk (show ((Over.map x').obj (𝟙_ (Over T))).left ⟶ (𝟙_ (Over S')).left from x')
    (by change x' ≫ 𝟙 S' = 𝟙 T ≫ x'; simp)

/-- Pull back a global section `y : 𝟙_ (Over S') ⟶ A'.toOver` along `x' : T ⟶ S'`. -/
def baseChangeSection {S' T : Scheme.{0}} (A' : AbelianScheme S') (x' : T ⟶ S')
    (y : 𝟙_ (Over S') ⟶ A'.toOver) :
    𝟙_ (Over T) ⟶ (A'.baseChange x').toOver :=
  (bcPointEquiv A' x' (𝟙_ (Over T))).symm (mapUnitToUnit x' ≫ y)

lemma baseChangeSection_left_comp_fst {S' T : Scheme.{0}} (A' : AbelianScheme S') (x' : T ⟶ S')
    (y : 𝟙_ (Over S') ⟶ A'.toOver) :
    (baseChangeSection A' x' y).left ≫ pullback.fst A'.toOver.hom x' = x' ≫ y.left := by
  have h1 := bcPointEquiv_apply_left A' x' (𝟙_ (Over T)) (baseChangeSection A' x' y)
  have h2 : bcPointEquiv A' x' (𝟙_ (Over T)) (baseChangeSection A' x' y) =
      mapUnitToUnit x' ≫ y :=
    (bcPointEquiv A' x' (𝟙_ (Over T))).apply_symm_apply (mapUnitToUnit x' ≫ y)
  rw [h2] at h1
  exact h1.symm

lemma baseChangeSection_pow {S' T : Scheme.{0}} (A' : AbelianScheme S') (x' : T ⟶ S')
    (y : 𝟙_ (Over S') ⟶ A'.toOver) (m : ℕ) :
    (baseChangeSection A' x' y) ^ m = baseChangeSection A' x' (y ^ m) := by
  let e := bcPointEquiv A' x' (𝟙_ (Over T))
  apply e.injective
  rw [map_pow]
  change (e (e.symm (mapUnitToUnit x' ≫ y))) ^ m = e (e.symm (mapUnitToUnit x' ≫ y ^ m))
  rw [e.apply_symm_apply, e.apply_symm_apply]
  induction m with
  | zero => simp [MonObj.comp_one]
  | succ m ih => rw [pow_succ, pow_succ, MonObj.comp_mul, ih]

lemma baseChangeSection_one {S' T : Scheme.{0}} (A' : AbelianScheme S') (x' : T ⟶ S') :
    baseChangeSection A' x' 1 = 1 := by
  let e := bcPointEquiv A' x' (𝟙_ (Over T))
  apply e.injective
  rw [map_one]
  change e (e.symm (mapUnitToUnit x' ≫ 1)) = 1
  rw [e.apply_symm_apply, MonObj.comp_one]

lemma translateOver_baseChangeSection_comm {S' T : Scheme.{0}} (A' : AbelianScheme S') (x' : T ⟶ S')
    (y : 𝟙_ (Over S') ⟶ A'.toOver) :
    (translateOver (A'.baseChange x') (baseChangeSection A' x' y)).left ≫
        pullback.fst A'.toOver.hom x' =
      pullback.fst A'.toOver.hom x' ≫ (translateOver A' y).left := by
  let push := bcPointEquiv A' x' (A'.baseChange x').toOver
  have h1 : (push (translateOver (A'.baseChange x') (baseChangeSection A' x' y))).left =
      (translateOver (A'.baseChange x') (baseChangeSection A' x' y)).left ≫
        pullback.fst A'.toOver.hom x' :=
    bcPointEquiv_apply_left A' x' _ _
  have h2 : push (translateOver (A'.baseChange x') (baseChangeSection A' x' y)) =
      push (𝟙 (A'.baseChange x').toOver) *
        push (toUnit (A'.baseChange x').toOver ≫ baseChangeSection A' x' y) :=
    map_mul push _ _
  have h3 : push (toUnit (A'.baseChange x').toOver ≫ baseChangeSection A' x' y) =
      push (𝟙 (A'.baseChange x').toOver) ≫ (toUnit A'.toOver ≫ y) := by
    apply Over.OverMorphism.ext
    rw [bcPointEquiv_apply_left, Over.comp_left, Over.comp_left, Over.comp_left,
      bcPointEquiv_apply_left]
    let p1 : (A'.baseChange x').toScheme ⟶ A'.toScheme := pullback.fst A'.toOver.hom x'
    change ((A'.baseChange x').toOver.hom ≫ (baseChangeSection A' x' y).left) ≫ p1 =
      (𝟙 _ ≫ p1) ≫ A'.toOver.hom ≫ y.left
    rw [Category.id_comp, Category.assoc]
    have hfst : (baseChangeSection A' x' y).left ≫ p1 = x' ≫ y.left :=
      baseChangeSection_left_comp_fst A' x' y
    have hcond : p1 ≫ A'.toOver.hom = (A'.baseChange x').toOver.hom ≫ x' :=
      pullback.condition
    rw [hfst, ← Category.assoc, ← Category.assoc, hcond]
  have h4 : push (translateOver (A'.baseChange x') (baseChangeSection A' x' y)) =
      push (𝟙 (A'.baseChange x').toOver) ≫ translateOver A' y := by
    rw [h2, h3, translateOver, MonObj.comp_mul, Category.comp_id]
  rw [← h1, h4, Over.comp_left, bcPointEquiv_apply_left]
  change (𝟙 _ ≫ pullback.fst A'.toOver.hom x') ≫ (translateOver A' y).left = _
  rw [Category.id_comp]

/-- **Main torsor splitting theorem:** over a connected reduced locally Noetherian base `S'` with
split `(ℓ^2)^s`-torsion, `ζ_{ℓ^s}`, and geometric-fiber injectivity `hker`,
`[ℓ^s]_* 𝒪_{A'} ≅ ⨁_{y ∈ A'[ℓ^s](S')} 𝒬_y`. -/
theorem pushforward_mulBy_iso_biproduct_transTwist
    {S' : Scheme.{0}} [ConnectedSpace S'] [IsLocallyNoetherian S'] [IsReduced S']
    (A' : AbelianScheme S') [IsCommMonObj A'.toOver] {g ℓ s : ℕ}
    [SmoothOfRelativeDimension g A'.toOver.hom]
    (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : Γ(S', ⊤))) (hs : 1 ≤ s) {ζ : Γ(S', ⊤)ˣ}
    (hζ : eval (ζ : Γ(S', ⊤)) (cyclotomic (ℓ ^ s) Γ(S', ⊤)) = 0)
    (M' : InvertibleSheaf A'.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A'.toOver A'.grpObj (LineBundleClass.mk M'))
    (hproj : RelProjEmbedding A' M')
    [Fintype (torsionSections A' (ℓ ^ s))]
    (hGcard : Fintype.card (torsionSections A' (ℓ ^ s)) = (ℓ ^ s) ^ (2 * g))
    (hroot : ∀ y : torsionSections A' (ℓ ^ s),
      ∃ z : torsionSections A' ((ℓ ^ 2) ^ s), z.1 ^ (ℓ ^ s) = y.1)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (x' : Spec (.of Ω) ⟶ S')
    (hinj : Function.Injective (fun y : torsionSections A' (ℓ ^ s) ↦ x' ≫ y.1.left))
    (hker : ∀ a : 𝟙_ (Over (Spec (.of Ω))) ⟶ (A'.baseChange x').toOver,
      a ^ (ℓ ^ s) = 1 →
      LineBundleClass.pullback (translateOver (A'.baseChange x') a).left
        (LineBundleClass.pullback (pullback.fst A'.toOver.hom x') (LineBundleClass.mk M')) =
      LineBundleClass.pullback (pullback.fst A'.toOver.hom x') (LineBundleClass.mk M') →
      a = 1) :
    Nonempty ((Scheme.Modules.pushforward (mulByOver A' (ℓ ^ s)).left).obj (𝟙_ A'.toScheme.Modules) ≅
      ⨁ (fun y : torsionSections A' (ℓ ^ s) ↦ (transTwistSheaf A' M' y.1).obj)) := by
  classical
  have : Nontrivial Γ(S', ⊤) := nontrivial_globalSections_of_nonempty S'
  have hℓpos : 0 < ℓ := hℓ.pos
  let G := torsionSections A' (ℓ ^ s)
  let _ : CommGroup G := { G.toGroup with mul_comm := fun a b ↦ Subtype.ext (mul_comm a.1 b.1) }
  have hDual_fin : Finite (G →* Subgroup.zpowers ζ) :=
    (Nat.card_pos_iff.mp (by
      rw [(card_and_sep_monoidHom_zpowers hℓ hℓu hs hζ (fun y : G ↦ Subtype.ext y.2)).1,
        Nat.card_eq_fintype_card, hGcard]
      positivity)).2
  let _ : Fintype (G →* Subgroup.zpowers ζ) := Fintype.ofFinite _
  let f := (mulByOver A' (ℓ ^ s)).left
  have hexist (y : G) :
      ∃ χ : G →* Subgroup.zpowers ζ,
        Nonempty ((transTwistSheaf A' M' y.1).obj ≅
          (torsorEigenbundle A' ℓ s hℓ hℓu hs hζ hGcard χ).obj) := by
    obtain ⟨z, hz⟩ := hroot y
    have hzpow : z.1 ^ ((ℓ ^ s) ^ 2) = 1 := by
      have : (ℓ ^ s) ^ 2 = (ℓ ^ 2) ^ s := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      rw [this]; exact z.2
    have htriv_cl := (pullback_mulByOver_transTwistClass A' (LineBundleClass.mk M') hpar hz hzpow).2
    rw [← mk_transTwistSheaf, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff] at htriv_cl
    obtain ⟨eQ⟩ := htriv_cl
    have htriv : Nonempty ((Scheme.Modules.pullback f).obj (transTwistSheaf A' M' y.1).obj ≅
        𝟙_ A'.toScheme.Modules) :=
      ⟨eqToIso (InvertibleSheaf.pullback_obj_obj f (transTwistSheaf A' M' y.1)).symm ≪≫ eQ⟩
    exact exists_torsorEigenbundle_iso_of_pullback_mulBy_trivial A' hℓ hℓu hs hζ M' hproj hGcard
      x' hinj (transTwistSheaf A' M' y.1) htriv
  choose χ hχ using hexist
  have hχ_inj : Function.Injective χ := by
    intro y₁ y₂ heq
    obtain ⟨e₁⟩ := hχ y₁
    obtain ⟨e₂⟩ := hχ y₂
    have heQ : Nonempty ((transTwistSheaf A' M' y₁.1).obj ≅ (transTwistSheaf A' M' y₂.1).obj) :=
      ⟨e₁ ≪≫ eqToIso (congrArg (fun c ↦ (torsorEigenbundle A' ℓ s hℓ hℓu hs hζ hGcard c).obj) heq) ≪≫ e₂.symm⟩
    have hcl : transTwistClass A' (LineBundleClass.mk M') y₁.1 =
        transTwistClass A' (LineBundleClass.mk M') y₂.1 := by
      rw [← mk_transTwistSheaf, ← mk_transTwistSheaf]
      exact LineBundleClass.mk_eq_mk_iff.mpr heQ
    let AΩ := A'.baseChange x'
    let p₁ : AΩ.toScheme ⟶ A'.toScheme := pullback.fst A'.toOver.hom x'
    let mΩ : LineBundleClass AΩ.toScheme := LineBundleClass.pullback p₁ (LineBundleClass.mk M')
    have hbase_triv (b : LineBundleClass S') :
        LineBundleClass.pullback p₁ (LineBundleClass.pullback A'.toOver.hom b) = 1 := by
      rw [LineBundleClass.pullback_comp]
      change LineBundleClass.pullback (pullback.fst A'.toOver.hom x' ≫ A'.toOver.hom) b = 1
      rw [pullback.condition, ← LineBundleClass.pullback_comp]
      have h1 : LineBundleClass.pullback x' b = 1 := Subsingleton.elim _ _
      rw [h1, LineBundleClass.pullback_one]
    have hpull_M₀ : LineBundleClass.pullback p₁ (normalizedClass A' (LineBundleClass.mk M')) = mΩ := by
      rw [normalizedClass, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
        hbase_triv, inv_one, mul_one]
    have hpull_twist (y : G) :
        LineBundleClass.pullback p₁ (transTwistClass A' (LineBundleClass.mk M') y.1) =
          LineBundleClass.pullback (translateOver AΩ (baseChangeSection A' x' y.1)).left mΩ * mΩ⁻¹ := by
      simp only [transTwistClass, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
        hpull_M₀, hbase_triv, inv_one, mul_one]
      rw [LineBundleClass.pullback_comp]
      have hcomm : p₁ ≫ (translateOver A' y.1).left =
          (translateOver AΩ (baseChangeSection A' x' y.1)).left ≫ p₁ :=
        (translateOver_baseChangeSection_comm A' x' y.1).symm
      rw [hcomm, ← LineBundleClass.pullback_comp, hpull_M₀]
    have hΩ := congrArg (LineBundleClass.pullback p₁) hcl
    rw [hpull_twist y₁, hpull_twist y₂] at hΩ
    have hΩ' : LineBundleClass.pullback (translateOver AΩ (baseChangeSection A' x' y₁.1)).left mΩ =
        LineBundleClass.pullback (translateOver AΩ (baseChangeSection A' x' y₂.1)).left mΩ :=
      mul_right_cancel hΩ
    let a₁ := baseChangeSection A' x' y₁.1
    let a₂ := baseChangeSection A' x' y₂.1
    let a := a₁ * a₂⁻¹
    have ha_pow : a ^ (ℓ ^ s) = 1 := by
      have ha1 : a₁ ^ (ℓ ^ s) = 1 := by rw [baseChangeSection_pow, y₁.2, baseChangeSection_one]
      have ha2 : a₂ ^ (ℓ ^ s) = 1 := by rw [baseChangeSection_pow, y₂.2, baseChangeSection_one]
      dsimp only [a]
      rw [mul_pow, inv_pow, ha1, ha2, inv_one, mul_one]
    have ha_fix : LineBundleClass.pullback (translateOver AΩ a).left mΩ = mΩ := by
      have htr : translateOver AΩ a₂⁻¹ ≫ translateOver AΩ a₁ = translateOver AΩ a := by
        rw [← translateOver_mul, mul_comm a₂⁻¹ a₁]
      have hid : translateOver AΩ a₂⁻¹ ≫ translateOver AΩ a₂ = 𝟙 AΩ.toOver := by
        rw [← translateOver_mul, inv_mul_cancel, translateOver_one]
      have hstep := congrArg (LineBundleClass.pullback (translateOver AΩ a₂⁻¹).left) hΩ'
      rw [LineBundleClass.pullback_comp _ _ mΩ, LineBundleClass.pullback_comp _ _ mΩ,
        ← Over.comp_left, ← Over.comp_left, htr, hid, Over.id_left, LineBundleClass.pullback_id] at hstep
      exact hstep
    have ha1 : a = 1 := hker a ha_pow ha_fix
    have haeq : a₁ = a₂ := eq_of_mul_inv_eq_one ha1
    apply hinj; dsimp only
    rw [← baseChangeSection_left_comp_fst A' x' y₁.1, ← baseChangeSection_left_comp_fst A' x' y₂.1]
    exact congrArg (fun u : 𝟙_ (Over (Spec (.of Ω))) ⟶ AΩ.toOver ↦ u.left ≫ pullback.fst A'.toOver.hom x') haeq
  have hcard : Fintype.card (G →* Subgroup.zpowers ζ) = Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using
      (card_and_sep_monoidHom_zpowers hℓ hℓu hs hζ (fun y : G ↦ Subtype.ext y.2)).1
  have hχ_bij : Function.Bijective χ :=
    (Fintype.bijective_iff_injective_and_card χ).mpr ⟨hχ_inj, hcard.symm⟩
  let eχ : G ≃ (G →* Subgroup.zpowers ζ) := Equiv.ofBijective χ hχ_bij
  exact ⟨torsorDecompIso A' ℓ s hℓ hℓu hs hζ hGcard ≪≫
    (biproduct.reindex eχ (fun c ↦ (torsorEigenbundle A' ℓ s hℓ hℓu hs hζ hGcard c).obj)).symm ≪≫
    biproduct.mapIso fun y ↦ (hχ y).some.symm⟩

/-- Pushing forward a translation pullback along `A → S` yields the original pushforward. -/
lemma pushforward_translate_pullback_iso {S : Scheme.{0}} (A : AbelianScheme S)
    [IsCommMonObj A.toOver] (y : 𝟙_ (Over S) ⟶ A.toOver) (F : A.toScheme.Modules) :
    Nonempty ((Scheme.Modules.pushforward A.toOver.hom).obj
        ((Scheme.Modules.pullback (translateOver A y).left).obj F) ≅
      (Scheme.Modules.pushforward A.toOver.hom).obj F) := by
  let ty := (translateOver A y).left
  let tyInv := (translateOver A y⁻¹).left
  have h1 : ty ≫ tyInv = 𝟙 A.toScheme := by
    rw [← Over.comp_left, ← translateOver_mul, mul_inv_cancel, translateOver_one]; rfl
  have h2 : tyInv ≫ ty = 𝟙 A.toScheme := by
    rw [← Over.comp_left, ← translateOver_mul, inv_mul_cancel, translateOver_one]; rfl
  have hty_w : tyInv ≫ A.toOver.hom = A.toOver.hom := Over.w (translateOver A y⁻¹)
  have : IsIso ty := ⟨tyInv, h1, h2⟩
  let ePull : (Scheme.Modules.pullback ty).obj F ≅ (Scheme.Modules.pushforward tyInv).obj F :=
    (Scheme.Hom.pullbackIsoPushforwardInv ty).app F ≪≫
      (Scheme.Modules.pushforwardCongr (show inv ty = tyInv from IsIso.inv_eq_of_hom_inv_id h1)).app F
  exact ⟨(Scheme.Modules.pushforward A.toOver.hom).mapIso ePull ≪≫
    (Scheme.Modules.pushforwardComp tyInv A.toOver.hom).app F ≪≫
    (Scheme.Modules.pushforwardCongr hty_w).app F⟩

/-- Transport the geometric-fiber polarization kernel condition across a base change `πP : S' ⟶ S`. -/
lemma hker_baseChange {S S' : Scheme.{0}} (πP : S' ⟶ S) (A : AbelianScheme S)
    [IsCommMonObj A.toOver] (M : InvertibleSheaf A.toScheme) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (x' : Spec (.of Ω) ⟶ S') (m : ℕ)
    (hker : ∀ a : 𝟙_ (Over (Spec (.of Ω))) ⟶ (A.baseChange (x' ≫ πP)).toOver,
      a ^ m = 1 →
      LineBundleClass.pullback (translateOver (A.baseChange (x' ≫ πP)) a).left
        (LineBundleClass.pullback (pullback.fst A.toOver.hom (x' ≫ πP)) (LineBundleClass.mk M)) =
      LineBundleClass.pullback (pullback.fst A.toOver.hom (x' ≫ πP)) (LineBundleClass.mk M) →
      a = 1) :
    let A' := A.baseChange πP
    let M' : InvertibleSheaf A'.toScheme := (InvertibleSheaf.pullback (pullback.fst A.toOver.hom πP)).obj M
    ∀ a : 𝟙_ (Over (Spec (.of Ω))) ⟶ (A'.baseChange x').toOver,
      a ^ m = 1 →
      LineBundleClass.pullback (translateOver (A'.baseChange x') a).left
        (LineBundleClass.pullback (pullback.fst A'.toOver.hom x') (LineBundleClass.mk M')) =
      LineBundleClass.pullback (pullback.fst A'.toOver.hom x') (LineBundleClass.mk M') →
      a = 1 := by
  intro A' M' a ha_pow ha_fix
  let AΩ' := A'.baseChange x'
  let AΩ := A.baseChange (x' ≫ πP)
  let p1' : AΩ'.toScheme ⟶ A'.toScheme := pullback.fst A'.toOver.hom x'
  let p1P : A'.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom πP
  let p1 : AΩ.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom (x' ≫ πP)
  have hpb := (IsPullback.of_hasPullback A'.toOver.hom x').paste_horiz
    (IsPullback.of_hasPullback A.toOver.hom πP)
  let isoA : AΩ'.toScheme ≅ AΩ.toScheme := hpb.isoPullback
  have hiso_fst : isoA.hom ≫ p1 = p1' ≫ p1P := hpb.isoPullback_hom_fst
  have hiso_snd : isoA.hom ≫ AΩ.toOver.hom = AΩ'.toOver.hom := hpb.isoPullback_hom_snd
  have hpb_ext {Z : Scheme.{0}} {u v : Z ⟶ AΩ.toScheme}
      (h1 : u ≫ p1 = v ≫ p1) (h2 : u ≫ AΩ.toOver.hom = v ≫ AΩ.toOver.hom) : u = v :=
    pullback.hom_ext h1 h2
  let e1 (T : Over (Spec (.of Ω))) := bcPointEquiv A' x' T
  let e2 (T : Over (Spec (.of Ω))) := bcPointEquiv A πP ((Over.map x').obj T)
  let e3 (T : Over (Spec (.of Ω))) := bcPointEquiv A (x' ≫ πP) T
  let castOver (T : Over (Spec (.of Ω))) :
      ((Over.map πP).obj ((Over.map x').obj T) ⟶ A.toOver) ≃*
        ((Over.map (x' ≫ πP)).obj T ⟶ A.toOver) :=
    { toFun := fun u ↦ Over.homMk u.left (by rw [Over.w u]; dsimp [Over.map]; rw [Category.assoc])
      invFun := fun u ↦ Over.homMk u.left (by rw [Over.w u]; dsimp [Over.map]; rw [Category.assoc])
      left_inv := fun _ ↦ Over.OverMorphism.ext rfl
      right_inv := fun _ ↦ Over.OverMorphism.ext rfl
      map_mul' := fun u v ↦ by
        apply Over.OverMorphism.ext
        let ιT : (Over.map (x' ≫ πP)).obj T ⟶ (Over.map πP).obj ((Over.map x').obj T) :=
          Over.homMk (𝟙 T.left) ((Category.id_comp _).trans (Category.assoc _ _ _))
        have hcomp : ιT ≫ (u * v) = (ιT ≫ u) * (ιT ≫ v) := MonObj.comp_mul ιT u v
        have hlu : ιT ≫ u = Over.homMk u.left ((Over.w u).trans (Category.assoc _ _ _)) :=
          Over.OverMorphism.ext (Category.id_comp _)
        have hlv : ιT ≫ v = Over.homMk v.left ((Over.w v).trans (Category.assoc _ _ _)) :=
          Over.OverMorphism.ext (Category.id_comp _)
        have hluv : ιT ≫ (u * v) = Over.homMk (u * v).left ((Over.w (u * v)).trans (Category.assoc _ _ _)) :=
          Over.OverMorphism.ext (Category.id_comp _)
        rw [hlu, hlv, hluv] at hcomp
        exact congrArg Over.Hom.left hcomp }
  let eAll (T : Over (Spec (.of Ω))) : (T ⟶ AΩ'.toOver) ≃* (T ⟶ AΩ.toOver) :=
    (e1 T).trans ((e2 T).trans ((castOver T).trans (e3 T).symm))
  have heAll_left (T : Over (Spec (.of Ω))) (u : T ⟶ AΩ'.toOver) :
      (eAll T u).left ≫ p1 = u.left ≫ p1' ≫ p1P := by
    have h3 := bcPointEquiv_apply_left A (x' ≫ πP) T (eAll T u)
    have h3' : e3 T (eAll T u) = castOver T (e2 T (e1 T u)) := (e3 T).apply_symm_apply _
    rw [h3'] at h3
    refine h3.symm.trans ?_
    change (e2 T (e1 T u)).left = _
    rw [bcPointEquiv_apply_left A πP, bcPointEquiv_apply_left A' x']
    exact Category.assoc u.left p1' p1P
  let aΩ : 𝟙_ (Over (Spec (.of Ω))) ⟶ AΩ.toOver := eAll (𝟙_ (Over (Spec (.of Ω)))) a
  have haΩ_pow : aΩ ^ m = 1 := by
    dsimp only [aΩ]; rw [← map_pow, ha_pow, map_one]
  have htr_comm : (translateOver AΩ' a).left ≫ isoA.hom = isoA.hom ≫ (translateOver AΩ aΩ).left := by
    let isoOver : AΩ'.toOver ⟶ AΩ.toOver := Over.homMk isoA.hom hiso_snd
    have hisoOver_left : isoOver.left = isoA.hom := rfl
    have hid_eq : eAll AΩ'.toOver (𝟙 AΩ'.toOver) = isoOver := by
      apply Over.OverMorphism.ext
      refine hpb_ext ?_ ((Over.w _).trans hiso_snd.symm)
      rw [heAll_left, Over.id_left, Category.id_comp, hisoOver_left, hiso_fst]
    have hconst : eAll AΩ'.toOver (toUnit AΩ'.toOver ≫ a) =
        isoOver ≫ (toUnit AΩ.toOver ≫ aΩ) := by
      apply Over.OverMorphism.ext
      refine hpb_ext ?_ ((Over.w _).trans (Over.w _).symm)
      rw [heAll_left, Over.comp_left, Over.comp_left, Over.comp_left, hisoOver_left,
        Category.assoc, Category.assoc, Category.assoc, ← heAll_left (𝟙_ (Over (Spec (.of Ω)))) a]
      change (AΩ'.toOver.hom ≫ aΩ.left) ≫ p1 = isoA.hom ≫ AΩ.toOver.hom ≫ aΩ.left ≫ p1
      rw [Category.assoc, ← Category.assoc isoA.hom, hiso_snd]
    have htr_map : eAll AΩ'.toOver (translateOver AΩ' a) = isoOver ≫ translateOver AΩ aΩ := by
      rw [translateOver, map_mul, hid_eq, hconst, translateOver, MonObj.comp_mul, Category.comp_id]
    refine hpb_ext ?_ ?_
    · rw [Category.assoc, hiso_fst, ← heAll_left AΩ'.toOver (translateOver AΩ' a), htr_map,
        Over.comp_left, hisoOver_left, Category.assoc]
    · rw [Category.assoc, hiso_snd, Over.w, Category.assoc, Over.w, hiso_snd]
  have haΩ_fix : LineBundleClass.pullback (translateOver AΩ aΩ).left
      (LineBundleClass.pullback p1 (LineBundleClass.mk M)) =
      LineBundleClass.pullback p1 (LineBundleClass.mk M) := by
    have hM' : LineBundleClass.pullback p1' (LineBundleClass.mk M') =
        LineBundleClass.pullback isoA.hom (LineBundleClass.pullback p1 (LineBundleClass.mk M)) := by
      have hmk : LineBundleClass.mk M' = LineBundleClass.pullback p1P (LineBundleClass.mk M) :=
        (LineBundleClass.pullback_mk p1P M).symm
      rw [hmk, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, hiso_fst]
    have hfix' : LineBundleClass.pullback (translateOver AΩ' a).left
        (LineBundleClass.pullback isoA.hom (LineBundleClass.pullback p1 (LineBundleClass.mk M))) =
        LineBundleClass.pullback isoA.hom (LineBundleClass.pullback p1 (LineBundleClass.mk M)) := by
      rw [← hM']; exact ha_fix
    have h1 := congrArg (LineBundleClass.pullback isoA.inv) hfix'
    rw [LineBundleClass.pullback_comp isoA.inv (translateOver AΩ' a).left,
      LineBundleClass.pullback_comp (isoA.inv ≫ (translateOver AΩ' a).left) isoA.hom,
      Category.assoc isoA.inv, htr_comm, ← Category.assoc, isoA.inv_hom_id, Category.id_comp,
      LineBundleClass.pullback_comp isoA.inv isoA.hom, isoA.inv_hom_id,
      LineBundleClass.pullback_id] at h1
    exact h1
  have haΩ_one : aΩ = 1 := hker aΩ haΩ_pow haΩ_fix
  exact (eAll (𝟙_ (Over (Spec (.of Ω))))).injective (haΩ_one.trans (map_one _).symm)

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
