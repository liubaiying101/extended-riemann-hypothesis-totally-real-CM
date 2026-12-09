module

public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
public import Lib.Shimura.AbelianScheme.TangentCoordinates
import Lib.HilbertGalois.Carayol.CarayolTangentLieChart
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.LocalRing.Basic

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

variable {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
  [IsCMField (cmCompositum F d)]
  {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
  {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
  {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
  (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ)

lemma carayol_exists_rank_one_factor {g : ℕ} {R K : Type*}
    [CommRing R] [IsLocalRing R] [Field K] (φ : R →+* K)
    {E₁ : Matrix (Fin g) (Fin g) R} (hE₁ : E₁ * E₁ = E₁)
    (hrank : Module.finrank K (LinearMap.range (E₁.map φ).mulVecLin) = 1) :
    ∃ (X₁ ξ₁ : Fin g → R) (k₁ : Fin g),
      IsUnit (X₁ k₁) ∧ E₁ = Matrix.vecMulVec X₁ ξ₁ ∧ E₁ *ᵥ X₁ = X₁ := by
  let f : (Fin g → R) →ₗ[R] (Fin g → R) := E₁.mulVecLin
  have hf_idem (v : Fin g → R) : f (f v) = f v := by
    change E₁ *ᵥ (E₁ *ᵥ v) = E₁ *ᵥ v
    rw [Matrix.mulVec_mulVec, hE₁]
  let P : Submodule R (Fin g → R) := LinearMap.range f
  have _ : Module.Projective R P :=
    Module.Projective.of_split (Submodule.subtype P)
      (LinearMap.codRestrict P f fun v ↦ ⟨v, rfl⟩)
      (by ext ⟨_, v, rfl⟩; exact congrFun (hf_idem v) _)
  have _ : Module.Finite R P :=
    Module.Finite.of_surjective f.rangeRestrict (fun ⟨_, v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩)
  have _ : Module.Free R P := Module.free_of_flat_of_isLocalRing
  have hP_rank : Module.finrank R P = 1 :=
    (carayol_idem_finrank_eq_of_ringHom φ hE₁).symm.trans hrank
  let b₀ := Module.Free.chooseBasis R P
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex R P) = 1 := by
    rw [← Module.finrank_eq_card_basis b₀, hP_rank]
  let bP : Module.Basis (Fin 1) R P := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  let X₁ : Fin g → R := (bP 0 : Fin g → R)
  have hX₁_fix : E₁ *ᵥ X₁ = X₁ := by
    obtain ⟨v, hv⟩ := (bP 0).2
    change f X₁ = X₁
    rw [show X₁ = f v from hv.symm]
    exact hf_idem v
  let ξ₁ : Fin g → R := fun j ↦ bP.repr ⟨E₁ *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩ 0
  have h_fac : E₁ = Matrix.vecMulVec X₁ ξ₁ := by
    ext i j
    have hcol : E₁ *ᵥ Pi.single j 1 = ξ₁ j • X₁ := by
      have hrepr := congrArg Subtype.val (bP.sum_repr ⟨E₁ *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩)
      simpa [Fin.sum_univ_one, ξ₁, X₁] using hrepr.symm
    have hi := congrFun hcol i
    simpa [Matrix.mulVec_single_one, Matrix.vecMulVec, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
  have h_dot : ξ₁ ⬝ᵥ X₁ = 1 := by
    have h1 : (ξ₁ ⬝ᵥ X₁) • bP 0 = (1 : R) • bP 0 := Subtype.ext <| by
      rw [one_smul, SetLike.val_smul]
      change (ξ₁ ⬝ᵥ X₁) • X₁ = X₁
      calc (ξ₁ ⬝ᵥ X₁) • X₁ = E₁ *ᵥ X₁ := by
            rw [h_fac, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
        _ = X₁ := hX₁_fix
    have hli := Fintype.linearIndependent_iff.mp bP.linearIndependent
      (fun _ : Fin 1 ↦ ξ₁ ⬝ᵥ X₁ - 1)
      (by simp [sub_smul, h1]) 0
    exact sub_eq_zero.mp hli
  have hsum : ∑ j : Fin g, ξ₁ j * X₁ j = 1 := h_dot
  obtain ⟨k₁, -, hk₁⟩ := IsLocalRing.exists_of_isUnit_sum (s := Finset.univ)
    (f := fun j ↦ ξ₁ j * X₁ j) (hsum.symm ▸ isUnit_one)
  exact ⟨X₁, ξ₁, k₁, isUnit_of_mul_isUnit_right hk₁, h_fac, hX₁_fix⟩




omit [NumberField.IsTotallyReal F] in
lemma carayol_pullback_quatAct_laws {T : Scheme} (x : CarayolThetaObject X T) :
    let quatAct : 𝒪.carrier → (x.groupScheme ⟶ x.groupScheme) :=
      fun q ↦ (Over.pullback x).map (X.quatAct q)
    (∀ q, New.IsLinear (R := 𝓞 (cmCompositum F d)) (quatAct q)) ∧
    (∀ q₁ q₂, quatAct (q₁ + q₂) = quatAct q₁ + quatAct q₂) ∧
    (∀ q₁ q₂, quatAct (q₁ * q₂) = quatAct q₂ ≫ quatAct q₁) ∧
    quatAct 1 = 𝟙 x.groupScheme ∧
    (∀ a : 𝓞 F, quatAct ⟨algebraMap F D.Carrier (a : F), 𝒪.int_mem a⟩ =
      algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a • 𝟙 x.groupScheme) ∧
    (∀ {U : Over T} (y : U ⟶ x.groupScheme) (q : 𝒪.carrier),
      x.isGroupBaseChange.pointEquiv (y ≫ quatAct q) =
        x.isGroupBaseChange.pointEquiv y ≫ X.quatAct q) := by
  intro quatAct
  have h_pt : ∀ {U : Over T} (y : U ⟶ x.groupScheme) (q : 𝒪.carrier),
      x.isGroupBaseChange.pointEquiv (y ≫ quatAct q) =
        x.isGroupBaseChange.pointEquiv y ≫ X.quatAct q := fun {U} y q ↦ by
    apply Over.OverMorphism.ext
    have hL : (Over.map x).map (y ≫ (Over.pullback x).map (X.quatAct q)) =
        (Over.map x).map y ≫ (Over.map x).map ((Over.pullback x).map (X.quatAct q)) :=
      Functor.map_comp _ _ _
    change ((Over.map x).map (y ≫ (Over.pullback x).map (X.quatAct q)) ≫ x.toFamily).left =
      (((Over.map x).map y ≫ x.toFamily) ≫ X.quatAct q).left
    have hC := Category.assoc ((Over.map x).map y)
      ((Over.map x).map ((Over.pullback x).map (X.quatAct q))) x.toFamily
    rw [hL, hC]
    dsimp only [CarayolThetaObject.toFamily]
    erw [(Over.mapPullbackAdj x).counit.naturality (X.quatAct q)]
    rfl
  have h_lin : ∀ q, New.IsLinear (R := 𝓞 (cmCompositum F d)) (quatAct q) := fun q ↦ by
    have : IsAddMonHom (X.quatAct q) := (X.quatAct_linear q).toIsAddMonHom
    have hadd : IsAddMonHom (quatAct q) := by
      refine New.isAdditive_of_universal ?_
      apply x.isGroupBaseChange.pointEquiv.injective
      rw [h_pt, map_add, AddMonObj.add_comp, ← h_pt, ← h_pt]
      exact (map_add x.isGroupBaseChange.pointEquiv _ _).symm
    refine { toIsAddMonHom := hadd, smul_id_comp := fun c ↦ ?_ }
    apply x.isGroupBaseChange.pointEquiv.injective
    have hq_lin := X.quatAct_linear q
    rw [h_pt, map_smul, hq_lin.smul_comp, ← h_pt, ← map_smul]
    simp only [Category.id_comp]
  refine ⟨h_lin, fun q₁ q₂ ↦ ?_, fun q₁ q₂ ↦ ?_, ?_, fun a ↦ ?_, fun y q ↦ h_pt y q⟩
  · apply x.isGroupBaseChange.pointEquiv.injective
    rw [← Category.id_comp (quatAct (q₁ + q₂)), h_pt, map_add, X.quatAct_add, AddMonObj.comp_add,
      ← h_pt, ← h_pt, Category.id_comp, Category.id_comp]
  · dsimp only [quatAct]; rw [X.quatAct_mul, (Over.pullback x).map_comp]; rfl
  · dsimp only [quatAct]; rw [X.quatAct_one, (Over.pullback x).map_id]; rfl
  · apply x.isGroupBaseChange.pointEquiv.injective
    rw [← Category.id_comp (quatAct _), h_pt, X.quatAct_int, New.ModuleObj.comp_smul,
      Category.comp_id, map_smul]

omit [NumberField.IsTotallyReal F] in
lemma carayol_isLieChart_pullback {B_M R : CommRingCat} [IsLocalRing B_M]
    {s : Spec B_M ⟶ S} {V : X.total.left.Opens}
    {z : Fin (carayolAbelianDim F) → Γ(X.total.left, V)}
    {mE : 𝓞 (cmCompositum F d) → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) B_M}
    {mD : 𝒪.carrier → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) B_M}
    (hmE_lie : ∀ {C : CommRingCat} {t : Spec C ⟶ S} {φ : B_M ⟶ C}, Spec.map φ ≫ s = t →
      New.IsLieChart X.total t V z fun a ↦ (mE a).map φ)
    (hmD_act : ∀ {C : CommRingCat} {t : Spec C ⟶ S} {φ : B_M ⟶ C}, Spec.map φ ≫ s = t →
      ∀ {C' : CommRingCat} {ψ : C ⟶ C'} [New.IsSqZeroExt ψ] {y : Over.mk t ⟶ X.total},
        New.IsInfinitesimal ψ y → ∀ q : 𝒪.carrier,
        New.tangentCoords z (y ≫ X.quatAct q) = (mD q).map φ *ᵥ New.tangentCoords z y)
    {x : CarayolThetaObject X (Spec R)} {φ : B_M ⟶ R} (hx : Spec.map φ ≫ s = x) :
    let V_x : x.groupScheme.left.Opens := x.toFamily.left ⁻¹ᵁ V
    let z_x : Fin (carayolAbelianDim F) → Γ(x.groupScheme.left, V_x) :=
      fun i ↦ x.toFamily.left.appLE V V_x (le_refl _) (z i)
    New.IsLieChart x.groupScheme (𝟙 (Spec R)) V_x z_x (fun a ↦ (mE a).map φ) ∧
    (∀ {C : CommRingCat} {φ_C : R ⟶ C} {t : Spec C ⟶ Spec R}, Spec.map φ_C ≫ 𝟙 (Spec R) = t →
      ∀ {C' : CommRingCat} {ψ : C ⟶ C'} [New.IsSqZeroExt ψ] {y : Over.mk t ⟶ x.groupScheme},
        New.IsInfinitesimal ψ y → ∀ q : 𝒪.carrier,
        New.tangentCoords z_x (y ≫ (Over.pullback x).map (X.quatAct q)) =
          ((mD q).map φ).map φ_C *ᵥ New.tangentCoords z_x y) := by
  intro V_x z_x
  have hbc := x.isGroupBaseChange
  have h_et_total : New.IsEtaleChart X.total.hom V z := (hmE_lie hx).isEtaleChart
  have h_et_x : New.IsEtaleChart x.groupScheme.hom V_x z_x := by
    intro C D ψ hψ t u l hu_in hut hl
    have hu_in' : New.LandsIn (u ≫ x.toFamily.left) V := fun p hp ↦ hu_in hp
    have hut' : (u ≫ x.toFamily.left) ≫ X.total.hom = Spec.map ψ ≫ (t ≫ x) := by
      rw [Category.assoc, hbc.isPullback.w, ← Category.assoc, hut, Category.assoc]
    have hl' : ψ ∘ l = (fun s ↦ New.PointFn.ofSection s D (u ≫ x.toFamily.left)) ∘ z := by
      ext i
      have h1 := congrFun hl i
      dsimp only [Function.comp_apply, z_x] at h1 ⊢
      rw [New.PointFn.ofSection_appLE x.toFamily.left (le_refl _) _ hu_in] at h1
      exact h1
    obtain ⟨y', ⟨hy'_red, hy'_coords⟩, hy'_uniq⟩ := h_et_total (u ≫ x.toFamily.left) l hu_in' hut' hl'
    let y_left : Spec C ⟶ x.groupScheme.left := hbc.isPullback.lift y'.left t y'.w
    let y : Over.mk t ⟶ Over.mk x.groupScheme.hom := Over.homMk y_left (hbc.isPullback.lift_snd _ _ _)
    have hy_in : New.LandsIn y.left V_x := hψ.landsIn_of_comp <| by
      have h_red : Spec.map ψ ≫ y.left = u := hbc.isPullback.hom_ext
        (by rw [Category.assoc]; erw [hbc.isPullback.lift_fst]; exact hy'_red)
        (by rw [Category.assoc]; erw [hbc.isPullback.lift_snd]; exact hut.symm)
      rwa [h_red]
    refine ⟨y, ⟨?_, ?_⟩, fun y₁ ⟨hy₁_red, hy₁_coords⟩ ↦ ?_⟩
    · exact hbc.isPullback.hom_ext
        (by rw [Category.assoc]; erw [hbc.isPullback.lift_fst]; exact hy'_red)
        (by rw [Category.assoc]; erw [hbc.isPullback.lift_snd]; exact hut.symm)
    · ext i
      dsimp only [Function.comp_apply, z_x]
      rw [New.PointFn.ofSection_appLE x.toFamily.left (le_refl _) _ hy_in]
      change New.PointFn.ofSection (z i) C (y_left ≫ x.toFamily.left) = l i
      rw [hbc.isPullback.lift_fst]
      exact congrFun hy'_coords i
    · have hy₁_in : New.LandsIn y₁.left V_x := hψ.landsIn_of_comp (hy₁_red ▸ hu_in)
      have hy₁' : (Over.homMk (y₁.left ≫ x.toFamily.left)
          (((Category.assoc _ _ _).trans (congrArg (y₁.left ≫ ·) hbc.isPullback.w)).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x) y₁.w))) :
          Over.mk (t ≫ x) ⟶ Over.mk X.total.hom) = y' :=
        hy'_uniq _ ⟨(by change Spec.map ψ ≫ (y₁.left ≫ x.toFamily.left) = _
                        rw [← Category.assoc, hy₁_red]), by
          ext i
          have h1 := congrFun hy₁_coords i
          dsimp only [Function.comp_apply, z_x] at h1
          rw [New.PointFn.ofSection_appLE x.toFamily.left (le_refl _) _ hy₁_in] at h1
          exact h1⟩
      exact Over.OverMorphism.ext (hbc.isPullback.hom_ext
        (by simpa [y, y_left] using congrArg CommaMorphism.left hy₁')
        (y₁.w.trans (hbc.isPullback.lift_snd _ _ _).symm))
  have h_zero_in {C : CommRingCat} {φ_C : R ⟶ C} {t : Spec C ⟶ Spec R}
      (ht : Spec.map φ_C ≫ 𝟙 (Spec R) = t) :
      New.LandsIn (0 : Over.mk t ⟶ x.groupScheme).left V_x := by
    have ht_spec : Spec.map (φ ≫ φ_C) ≫ s = t ≫ x := by
      rw [Spec.map_comp, Category.assoc, hx, ← ht, Category.comp_id]
    have h_tot := (hmE_lie (C := C) (t := t ≫ x) (φ := φ ≫ φ_C) ht_spec).zero_landsIn
      (by rw [Spec.map_id, Category.id_comp])
    intro p hp
    have h_pt : (0 : Over.mk t ⟶ x.groupScheme).left ≫ x.toFamily.left =
        (0 : Over.mk (t ≫ x) ⟶ X.total).left :=
      congrArg CommaMorphism.left hbc.pointEquiv.map_zero
    change ((0 : Over.mk t ⟶ x.groupScheme).left ≫ x.toFamily.left) p ∈ V
    rw [h_pt]
    exact h_tot hp
  have h_tc_eq {C : CommRingCat} {φ_C : R ⟶ C} {t : Spec C ⟶ Spec R}
      (ht : Spec.map φ_C ≫ 𝟙 (Spec R) = t) {C' : CommRingCat} {ψ : C ⟶ C'}
      [hψ : New.IsSqZeroExt ψ] (y : Over.mk t ⟶ x.groupScheme) (hy : New.IsInfinitesimal ψ y) :
      New.tangentCoords z_x y =
        New.tangentCoords z ((Over.map x).map y ≫ x.toFamily) := by
    have hy_in : New.LandsIn y.left V_x :=
      hψ.landsIn_of_comp (hy.map_comp_left ▸ (h_zero_in ht).comp _)
    have h0_in : New.LandsIn (0 : Over.mk t ⟶ x.groupScheme).left V_x := h_zero_in ht
    have h0_pt : (0 : Over.mk t ⟶ x.groupScheme).left ≫ x.toFamily.left =
        (0 : Over.mk (t ≫ x) ⟶ X.total).left :=
      congrArg CommaMorphism.left hbc.pointEquiv.map_zero
    ext i
    dsimp only [New.tangentCoords, z_x]
    rw [New.PointFn.ofSection_appLE x.toFamily.left (le_refl _) _ hy_in,
      New.PointFn.ofSection_appLE x.toFamily.left (le_refl _) _ h0_in]
    change New.PointFn.ofSection (z i) C (y.left ≫ x.toFamily.left) -
        New.PointFn.ofSection (z i) C ((0 : Over.mk t ⟶ x.groupScheme).left ≫ x.toFamily.left) =
      New.PointFn.ofSection (z i) C ((Over.map x).map y ≫ x.toFamily).left -
        New.PointFn.ofSection (z i) C (0 : Over.mk (t ≫ x) ⟶ X.total).left
    rw [h0_pt]
    rfl
  have h_inf_push {C : CommRingCat} {t : Spec C ⟶ Spec R} {C' : CommRingCat} {ψ : C ⟶ C'}
      {y : Over.mk t ⟶ x.groupScheme} (hy : New.IsInfinitesimal ψ y) :
      New.IsInfinitesimal ψ ((Over.map x).map y ≫ x.toFamily) := by
    apply Over.OverMorphism.ext
    have h1 := congrArg CommaMorphism.left hy
    change Spec.map ψ ≫ (y.left ≫ x.toFamily.left) =
      (0 : Over.mk (Spec.map ψ ≫ t ≫ x) ⟶ X.total).left
    have h0_pt : (0 : Over.mk (Spec.map ψ ≫ t) ⟶ x.groupScheme).left ≫ x.toFamily.left =
        (0 : Over.mk (Spec.map ψ ≫ t ≫ x) ⟶ X.total).left :=
      congrArg CommaMorphism.left ((hbc.pointEquiv (T := Over.mk (Spec.map ψ ≫ t))).map_zero)
    have h1' : Spec.map ψ ≫ y.left = (0 : Over.mk (Spec.map ψ ≫ t) ⟶ x.groupScheme).left := h1
    calc Spec.map ψ ≫ (y.left ≫ x.toFamily.left)
        = (Spec.map ψ ≫ y.left) ≫ x.toFamily.left := (Category.assoc _ _ _).symm
      _ = (0 : Over.mk (Spec.map ψ ≫ t) ⟶ x.groupScheme).left ≫ x.toFamily.left := by rw [h1']
      _ = (0 : Over.mk (Spec.map ψ ≫ t ≫ x) ⟶ X.total).left := h0_pt
  refine ⟨New.IsLieChart.of_isEtaleChart h_et_x (fun C φ_C t ht ↦ h_zero_in ht)
      (fun C φ_C t ht D ψ _ y hy a ↦ ?_) (fun C φ_C t ht D ψ _ y y' hy hy' ↦ ?_),
    fun {C φ_C t} ht {C' ψ} _ {y} hy q ↦ ?_⟩
  · have ht' : Spec.map (φ ≫ φ_C) ≫ s = t ≫ x := by
      rw [Spec.map_comp, Category.assoc, hx, ← ht, Category.comp_id]
    have hlie' := hmE_lie ht'
    rw [h_tc_eq ht (a • y) (hy.smul a), h_tc_eq ht y hy]
    change New.tangentCoords z (hbc.pointEquiv (a • y)) = _
    rw [map_smul]
    change New.tangentCoords z (a • ((Over.map x).map y ≫ x.toFamily)) = _
    have h_id : Spec.map (𝟙 C) ≫ (t ≫ x) = t ≫ x := by rw [Spec.map_id, Category.id_comp]
    simpa [Matrix.map_map] using ((hlie'.2 h_id).2 (h_inf_push hy)).1 a
  · have ht' : Spec.map (φ ≫ φ_C) ≫ s = t ≫ x := by
      rw [Spec.map_comp, Category.assoc, hx, ← ht, Category.comp_id]
    have hlie' := hmE_lie ht'
    have hadd_inf : New.IsInfinitesimal ψ (y + y') := by
      rw [New.IsInfinitesimal, AddMonObj.comp_add, hy, hy', add_zero]
    rw [h_tc_eq ht (y + y') hadd_inf, h_tc_eq ht y hy, h_tc_eq ht y' hy']
    change New.tangentCoords z (hbc.pointEquiv (y + y')) = _
    rw [map_add]
    have h_id : Spec.map (𝟙 C) ≫ (t ≫ x) = t ≫ x := by rw [Spec.map_id, Category.id_comp]
    exact hlie'.tangentCoords_add h_id (h_inf_push hy) (h_inf_push hy')
  · have ht' : Spec.map (φ ≫ φ_C) ≫ s = t ≫ x := by
      rw [Spec.map_comp, Category.assoc, hx, ← ht, Category.comp_id]
    have hlin := (carayol_pullback_quatAct_laws X x).1 q
    have hinf_q : New.IsInfinitesimal ψ (y ≫ (Over.pullback x).map (X.quatAct q)) := by
      have h1 := congrArg (· ≫ (Over.pullback x).map (X.quatAct q)) hy
      rw [New.IsInfinitesimal]
      change ((Over.homMk (Spec.map ψ) rfl : Over.mk (Spec.map ψ ≫ t) ⟶ Over.mk t) ≫ y) ≫
        (Over.pullback x).map (X.quatAct q) = 0
      let f_q := (Over.pullback x).map (X.quatAct q)
      exact h1.trans (@AddMonObj.zero_comp _ _ _ _ _ _ _ _ f_q hlin.toIsAddMonHom)
    rw [h_tc_eq ht (y ≫ (Over.pullback x).map (X.quatAct q)) hinf_q, h_tc_eq ht y hy]
    have hpt := (carayol_pullback_quatAct_laws X x).2.2.2.2.2 y q
    change New.tangentCoords z (hbc.pointEquiv (y ≫ (Over.pullback x).map (X.quatAct q))) = _
    rw [hpt]
    change New.tangentCoords z ((Over.map x).map y ≫ x.toFamily ≫ X.quatAct q) = _
    simpa [Matrix.map_map] using hmD_act ht' (h_inf_push hy) q


end Lib.HilbertGalois.Carayol
