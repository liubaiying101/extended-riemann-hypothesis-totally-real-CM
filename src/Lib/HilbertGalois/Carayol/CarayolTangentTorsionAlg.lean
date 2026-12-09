module

public import Lib.General.Geometry.PointsOfProperSchemes
public import Lib.HilbertGalois.Carayol.CarayolMoritaSplitting
public import Lib.HilbertGalois.Carayol.CarayolSpanningCoordsAux
import Lib.HilbertGalois.Carayol.CarayolTangentRankOne
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section TorsionAlg

variable {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
  [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
  {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
  {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
  {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
  (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ)

/-- Pullback of `X.quatAct q` to `x.groupScheme`, typed as an endomorphism of `x.groupScheme`. -/
def carayolPullbackQuatAct {T : Scheme} (x : CarayolThetaObject X T) (q : 𝒪.carrier) :
    x.groupScheme ⟶ x.groupScheme :=
  (Over.pullback x).map (X.quatAct q)

omit [NumberField.IsTotallyReal F] in
lemma carayolPullbackQuatAct_linear {T : Scheme} (x : CarayolThetaObject X T) (q : 𝒪.carrier) :
    New.IsLinear (R := 𝓞 (cmCompositum F d)) (carayolPullbackQuatAct X x q) :=
  (carayol_pullback_quatAct_laws X x).1 q

variable {k : Type} [Field k] (x₀_k : CarayolThetaObject X (Spec (CommRingCat.of k)))
  (wE : New.FinPlace (cmCompositum F d)) (U : CarayolLocalMatrixUnits 𝒪 (wE.below F))

/-- The functor of `C`-points of the Morita direct-summand torsion subgroup scheme `e₁₁ A[wE]`
over `k`. -/
def CarayolTorsionFun (C : Type) [CommRing C] [Algebra k C] : Type :=
  { y : New.specOver k C ⟶ x₀_k.groupScheme //
    (∀ a ∈ wE.asIdeal, a • y = 0) ∧ y ≫ carayolPullbackQuatAct X x₀_k U.q₁₁ = y }

omit [NumberField.IsTotallyReal F] in
@[ext]
lemma CarayolTorsionFun.ext {C : Type} [CommRing C] [Algebra k C]
    {x y : CarayolTorsionFun X x₀_k wE U C} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

instance carayolTorsionFunAddCommGroup (C : Type) [CommRing C] [Algebra k C] :
    AddCommGroup (CarayolTorsionFun X x₀_k wE U C) :=
  letI : IsAddMonHom (carayolPullbackQuatAct X x₀_k U.q₁₁) :=
    (carayolPullbackQuatAct_linear X x₀_k U.q₁₁).toIsAddMonHom
  { zero := ⟨0, fun a _ ↦ smul_zero a, AddMonObj.zero_comp _⟩
    add := fun x y ↦ ⟨x.1 + y.1, fun a ha ↦ by rw [smul_add, x.2.1 a ha, y.2.1 a ha, add_zero],
      by rw [AddMonObj.add_comp, x.2.2, y.2.2]⟩
    neg := fun x ↦ ⟨-x.1, fun a ha ↦ by rw [smul_neg, x.2.1 a ha, neg_zero],
      by rw [AddGrpObj.neg_comp, x.2.2]⟩
    sub := fun x y ↦ ⟨x.1 - y.1, fun a ha ↦ by rw [smul_sub, x.2.1 a ha, y.2.1 a ha, sub_zero],
      by rw [AddGrpObj.sub_comp, x.2.2, y.2.2]⟩
    add_assoc := fun a b c ↦ Subtype.ext (add_assoc _ _ _)
    zero_add := fun a ↦ Subtype.ext (zero_add _)
    add_zero := fun a ↦ Subtype.ext (add_zero _)
    nsmul := fun n x ↦ ⟨n • x.1, fun a ha ↦ by rw [smul_comm, x.2.1 a ha, smul_zero], by
      induction n with
      | zero => rw [zero_smul, AddMonObj.zero_comp]
      | succ m ih => rw [succ_nsmul, AddMonObj.add_comp, ih, x.2.2]⟩
    zsmul := fun z x ↦ ⟨z • x.1, fun a ha ↦ by rw [smul_comm, x.2.1 a ha, smul_zero], by
      induction z using Int.induction_on with
      | zero => rw [zero_smul, AddMonObj.zero_comp]
      | succ m ih => rw [add_zsmul, one_zsmul, AddMonObj.add_comp, ih, x.2.2]
      | pred m ih =>
        rw [sub_zsmul, one_zsmul, AddMonObj.add_comp, AddGrpObj.neg_comp, ih, x.2.2]⟩
    neg_add_cancel := fun a ↦ Subtype.ext (neg_add_cancel _)
    add_comm := fun a b ↦ Subtype.ext (add_comm _ _)
    sub_eq_add_neg := fun a b ↦ Subtype.ext (sub_eq_add_neg _ _)
    nsmul_zero := fun a ↦ Subtype.ext (zero_smul ℕ _)
    nsmul_succ := fun n a ↦ Subtype.ext (succ_nsmul _ _)
    zsmul_zero' := fun a ↦ Subtype.ext (zero_smul ℤ _)
    zsmul_succ' := fun n a ↦ Subtype.ext (by
      change (Int.ofNat n.succ) • a.1 = (Int.ofNat n) • a.1 + a.1
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_succ, add_zsmul, one_zsmul])
    zsmul_neg' := fun n a ↦ Subtype.ext (by
      change (Int.negSucc n) • a.1 = -(↑(n + 1) • a.1)
      rw [Int.negSucc_eq, neg_zsmul]; norm_cast) }

instance carayolTorsionFunModule (C : Type) [CommRing C] [Algebra k C] :
    Module (𝓞 (cmCompositum F d)) (CarayolTorsionFun X x₀_k wE U C) where
  smul a x := ⟨a • x.1, fun b hb ↦ by rw [smul_comm, x.2.1 b hb, smul_zero], by
    have hlin := carayolPullbackQuatAct_linear X x₀_k U.q₁₁
    rw [hlin.smul_comp a x.1, x.2.2]⟩
  one_smul x := Subtype.ext (one_smul _ _)
  mul_smul a b x := Subtype.ext (mul_smul a b x.1)
  smul_zero a := Subtype.ext (smul_zero a)
  smul_add a x y := Subtype.ext (smul_add a x.1 y.1)
  add_smul a b x := Subtype.ext (add_smul a b x.1)
  zero_smul x := Subtype.ext (zero_smul (𝓞 (cmCompositum F d)) x.1)

omit [NumberField.IsTotallyReal F] in
@[simp] lemma CarayolTorsionFun.coe_zero {C : Type} [CommRing C] [Algebra k C] :
    (0 : CarayolTorsionFun X x₀_k wE U C).1 = 0 := rfl

omit [NumberField.IsTotallyReal F] in
@[simp] lemma CarayolTorsionFun.coe_add {C : Type} [CommRing C] [Algebra k C]
    (x y : CarayolTorsionFun X x₀_k wE U C) : (x + y).1 = x.1 + y.1 := rfl

omit [NumberField.IsTotallyReal F] in
@[simp] lemma CarayolTorsionFun.coe_neg {C : Type} [CommRing C] [Algebra k C]
    (x : CarayolTorsionFun X x₀_k wE U C) : (-x).1 = -x.1 := rfl

omit [NumberField.IsTotallyReal F] in
@[simp] lemma CarayolTorsionFun.coe_sub {C : Type} [CommRing C] [Algebra k C]
    (x y : CarayolTorsionFun X x₀_k wE U C) : (x - y).1 = x.1 - y.1 := rfl

omit [NumberField.IsTotallyReal F] in
@[simp] lemma CarayolTorsionFun.coe_smul {C : Type} [CommRing C] [Algebra k C]
    (a : 𝓞 (cmCompositum F d)) (x : CarayolTorsionFun X x₀_k wE U C) :
    (a • x).1 = a • x.1 := rfl

omit [NumberField.IsTotallyReal F] in
private lemma carayolTorsion_comm_quatAct {V : Type} [CommRing V] [Algebra V k]
    {x_V : CarayolThetaObject X (Spec (CommRingCat.of V))}
    (hx_Vk : New.specMap (algebraMap V k) ≫ x_V = x₀_k)
    {C : Type} [CommRing C] [Algebra k C]
    (u : New.specOver k C ⟶ x₀_k.groupScheme) (q : 𝒪.carrier) :
    (carayol_isGroupBaseChange_pullbackMap hx_Vk).pointEquiv
        (u ≫ carayolPullbackQuatAct X x₀_k q) =
      (carayol_isGroupBaseChange_pullbackMap hx_Vk).pointEquiv u ≫
        carayolPullbackQuatAct X x_V q := by
  let hq_Vk := carayol_isGroupBaseChange_pullbackMap hx_Vk
  have hquat_k := carayol_pullback_quatAct_laws X x₀_k
  have hquat_V := carayol_pullback_quatAct_laws X x_V
  apply Over.OverMorphism.ext
  have h_eq_V : x_V.isGroupBaseChange.pointEquiv
      (hq_Vk.pointEquiv (u ≫ carayolPullbackQuatAct X x₀_k q)) =
      x_V.isGroupBaseChange.pointEquiv
        (hq_Vk.pointEquiv u ≫ carayolPullbackQuatAct X x_V q) := by
    apply Over.OverMorphism.ext
    rw [show carayolPullbackQuatAct X x_V q = (Over.pullback x_V).map (X.quatAct q) from rfl,
      hquat_V.2.2.2.2.2]
    have hq_Vk_comp : (x_V.pullbackMap hx_Vk).left ≫ x_V.toFamily.left = x₀_k.toFamily.left :=
      x_V.isGroupBaseChange.isPullback.lift_fst _ _ _
    have h_pb : ∀ v : New.specOver k C ⟶ x₀_k.groupScheme,
        (x_V.isGroupBaseChange.pointEquiv (hq_Vk.pointEquiv v)).left =
          (x₀_k.isGroupBaseChange.pointEquiv v).left := fun v ↦ by
      change ((hq_Vk.pointEquiv v).left ≫ x_V.toFamily.left) = v.left ≫ x₀_k.toFamily.left
      rw [New.IsGroupBaseChange.pointEquiv_apply]
      change (v.left ≫ (x_V.pullbackMap hx_Vk).left) ≫ x_V.toFamily.left = _
      rw [Category.assoc, hq_Vk_comp]
    rw [h_pb, Over.comp_left, h_pb,
      show carayolPullbackQuatAct X x₀_k q = (Over.pullback x₀_k).map (X.quatAct q) from rfl,
      hquat_k.2.2.2.2.2, Over.comp_left]
  exact congrArg CommaMorphism.left (x_V.isGroupBaseChange.pointEquiv.injective h_eq_V)

def carayolIdVk {V k C : Type} [CommRing V] [CommRing k] [CommRing C]
    [Algebra V k] [Algebra k C] [Algebra V C] [IsScalarTower V k C] :
    (Over.map (New.specMap (algebraMap V k))).obj (New.specOver k C) ⟶ New.specOver V C :=
  Over.homMk (𝟙 _) (by
    rw [Category.id_comp]
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext r; exact IsScalarTower.algebraMap_apply V k C r)

def carayolIdVkInv {V k C : Type} [CommRing V] [CommRing k] [CommRing C]
    [Algebra V k] [Algebra k C] [Algebra V C] [IsScalarTower V k C] :
    New.specOver V C ⟶ (Over.map (New.specMap (algebraMap V k))).obj (New.specOver k C) :=
  Over.homMk (𝟙 _) (by
    rw [Category.id_comp]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext r; exact (IsScalarTower.algebraMap_apply V k C r).symm)

/-- Equivalence between `k`-algebra homomorphisms `k ⊗_V S₁ →ₐ[k] C` and `C`-points of the
Morita torsion summand `CarayolTorsionFun X x₀_k wE U C`. -/
def carayolTorsionAlgEquiv {V : Type} [CommRing V] [Algebra V k]
    {x_V : CarayolThetaObject X (Spec (CommRingCat.of V))}
    (hx_Vk : New.specMap (algebraMap V k) ≫ x_V = x₀_k)
    {S₁ : Type} [CommRing S₁] [Algebra V S₁]
    {ι₁ : New.specOver V S₁ ⟶ x_V.groupScheme} (hι₁_mono : Mono ι₁)
    (hι₁_univ : ∀ ⦃T : Over (Spec (CommRingCat.of V))⦄ (y : T ⟶ x_V.groupScheme),
      (∃ z : T ⟶ New.specOver V S₁, z ≫ ι₁ = y) ↔
      (∀ a ∈ wE.asIdeal, a • y = 0) ∧ y ≫ carayolPullbackQuatAct X x_V U.q₁₁ = y)
    (C : Type) [CommRing C] [Algebra k C] :
    (TensorProduct V k S₁ →ₐ[k] C) ≃ CarayolTorsionFun X x₀_k wE U C := by
  let hq_Vk := carayol_isGroupBaseChange_pullbackMap hx_Vk
  let : Algebra V C := ((algebraMap k C).comp (algebraMap V k)).toAlgebra
  have _ : IsScalarTower V k C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact
    { toFun := fun φ ↦
        let φ_S1 : S₁ →ₐ[V] C := (φ.restrictScalars V).comp Algebra.TensorProduct.includeRight
        let y_VC : New.specOver V C ⟶ x_V.groupScheme := New.specOver.map φ_S1 ≫ ι₁
        let y_k : New.specOver k C ⟶ x₀_k.groupScheme := hq_Vk.pointEquiv.symm (carayolIdVk ≫ y_VC)
        ⟨y_k, fun a ha ↦ hq_Vk.pointEquiv.injective (by
            rw [map_smul, map_zero, hq_Vk.pointEquiv.apply_symm_apply,
              ← New.ModuleObj.comp_smul, (hι₁_univ y_VC).mp ⟨New.specOver.map φ_S1, rfl⟩ |>.1 a ha,
              AddMonObj.comp_zero]),
          hq_Vk.pointEquiv.injective (by
            rw [carayolTorsion_comm_quatAct X x₀_k hx_Vk, hq_Vk.pointEquiv.apply_symm_apply,
              Category.assoc, (hι₁_univ y_VC).mp ⟨New.specOver.map φ_S1, rfl⟩ |>.2])⟩
      invFun := fun ⟨y, hy_wE, hy_q11⟩ ↦
        let y_VC : New.specOver V C ⟶ x_V.groupScheme := carayolIdVkInv ≫ hq_Vk.pointEquiv y
        have hy_VC : (∀ a ∈ wE.asIdeal, a • y_VC = 0) ∧
            y_VC ≫ carayolPullbackQuatAct X x_V U.q₁₁ = y_VC := by
          refine ⟨fun a ha ↦ ?_, ?_⟩
          · rw [← New.ModuleObj.comp_smul, ← map_smul, hy_wE a ha, map_zero, AddMonObj.comp_zero]
          · rw [Category.assoc, ← carayolTorsion_comm_quatAct X x₀_k hx_Vk, hy_q11]
        let z_VC := Classical.choose ((hι₁_univ y_VC).mpr hy_VC)
        let φ_S1 : S₁ →ₐ[V] C := (New.specOver.map_bijective.surjective z_VC).choose
        Algebra.TensorProduct.lift (Algebra.ofId k C) φ_S1 (fun _ _ ↦ mul_comm _ _)
      left_inv := fun φ ↦ by
        apply Algebra.TensorProduct.ext (by ext)
        ext s
        set y_VC := carayolIdVkInv ≫ hq_Vk.pointEquiv (hq_Vk.pointEquiv.symm
          (carayolIdVk ≫ New.specOver.map ((φ.restrictScalars V).comp
            Algebra.TensorProduct.includeRight) ≫ ι₁))
        have h_eq : y_VC = New.specOver.map ((φ.restrictScalars V).comp
            Algebra.TensorProduct.includeRight) ≫ ι₁ := by
          dsimp only [y_VC]
          rw [hq_Vk.pointEquiv.apply_symm_apply, ← Category.assoc,
            show carayolIdVkInv (V := V) (k := k) (C := C) ≫ carayolIdVk = 𝟙 _ from
              Over.OverMorphism.ext (Category.id_comp _),
            Category.id_comp]
        have hy_VC_cond : (∀ a ∈ wE.asIdeal, a • y_VC = 0) ∧
            y_VC ≫ carayolPullbackQuatAct X x_V U.q₁₁ = y_VC :=
          (hι₁_univ y_VC).mp ⟨New.specOver.map ((φ.restrictScalars V).comp
            Algebra.TensorProduct.includeRight), h_eq.symm⟩
        set z_VC := Classical.choose ((hι₁_univ y_VC).mpr hy_VC_cond)
        have hz_spec := Classical.choose_spec ((hι₁_univ y_VC).mpr hy_VC_cond)
        have h_map := (New.specOver.map_bijective.surjective z_VC).choose_spec
        let φ_S1 : S₁ →ₐ[V] C := (New.specOver.map_bijective.surjective z_VC).choose
        have hz_eq : New.specOver.map φ_S1 =
            New.specOver.map ((φ.restrictScalars V).comp Algebra.TensorProduct.includeRight) :=
          hι₁_mono.right_cancellation _ _ (by rw [h_map, hz_spec, h_eq])
        have h_inj := New.specOver.map_bijective.injective hz_eq
        have h1 := Algebra.TensorProduct.lift_tmul (Algebra.ofId k C) φ_S1
          (fun _ _ ↦ mul_comm _ _) (1 : k) s
        dsimp at h1 ⊢
        rw [h1, map_one, one_mul]
        exact AlgHom.congr_fun h_inj s
      right_inv := fun ⟨y, hy_wE, hy_q11⟩ ↦ Subtype.ext <| by
        set y_VC := carayolIdVkInv ≫ hq_Vk.pointEquiv y
        have hy_VC_cond : (∀ a ∈ wE.asIdeal, a • y_VC = 0) ∧
            y_VC ≫ carayolPullbackQuatAct X x_V U.q₁₁ = y_VC := by
          refine ⟨fun a ha ↦ ?_, ?_⟩
          · rw [← New.ModuleObj.comp_smul, ← map_smul, hy_wE a ha, map_zero, AddMonObj.comp_zero]
          · rw [Category.assoc, ← carayolTorsion_comm_quatAct X x₀_k hx_Vk, hy_q11]
        set z_VC := Classical.choose ((hι₁_univ y_VC).mpr hy_VC_cond)
        have hz_spec := Classical.choose_spec ((hι₁_univ y_VC).mpr hy_VC_cond)
        let φ_S1 : S₁ →ₐ[V] C := (New.specOver.map_bijective.surjective z_VC).choose
        have h_map : New.specOver.map φ_S1 = z_VC :=
          (New.specOver.map_bijective.surjective z_VC).choose_spec
        have h_incl : ((Algebra.TensorProduct.lift (Algebra.ofId k C) φ_S1
            (fun _ _ ↦ mul_comm _ _)).restrictScalars V).comp
            Algebra.TensorProduct.includeRight = φ_S1 := by
          ext s
          have h1 := Algebra.TensorProduct.lift_tmul (Algebra.ofId k C) φ_S1
            (fun _ _ ↦ mul_comm _ _) (1 : k) s
          dsimp at h1 ⊢
          rw [h1, map_one, one_mul]
        apply hq_Vk.pointEquiv.injective
        rw [hq_Vk.pointEquiv.apply_symm_apply, h_incl, h_map, hz_spec, ← Category.assoc,
          show carayolIdVk (V := V) (k := k) (C := C) ≫ carayolIdVkInv = 𝟙 _ from
            Over.OverMorphism.ext (Category.id_comp _),
          Category.id_comp] }

omit [NumberField.IsTotallyReal F] in
/-- Naturality of `carayolTorsionAlgEquiv` in `k`-algebra homomorphisms `ψ : C →ₐ[k] C'`. -/
lemma carayolTorsionAlgEquiv_naturality {V : Type} [CommRing V] [Algebra V k]
    {x_V : CarayolThetaObject X (Spec (CommRingCat.of V))}
    (hx_Vk : New.specMap (algebraMap V k) ≫ x_V = x₀_k)
    {S₁ : Type} [CommRing S₁] [Algebra V S₁]
    {ι₁ : New.specOver V S₁ ⟶ x_V.groupScheme} (hι₁_mono : Mono ι₁)
    (hι₁_univ : ∀ ⦃T : Over (Spec (CommRingCat.of V))⦄ (y : T ⟶ x_V.groupScheme),
      (∃ z : T ⟶ New.specOver V S₁, z ≫ ι₁ = y) ↔
      (∀ a ∈ wE.asIdeal, a • y = 0) ∧ y ≫ carayolPullbackQuatAct X x_V U.q₁₁ = y)
    {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C']
    (ψ : C →ₐ[k] C') (φ : TensorProduct V k S₁ →ₐ[k] C) :
    let e := carayolTorsionAlgEquiv X x₀_k wE U hx_Vk hι₁_mono hι₁_univ
    (e C' (ψ.comp φ)).1 =
      Over.homMk (Spec.map (CommRingCat.ofHom ψ.toRingHom)) (by
        change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2; ext c; exact AlgHom.commutes ψ c) ≫ (e C φ).1 := by
  intro e
  let hq_Vk := carayol_isGroupBaseChange_pullbackMap hx_Vk
  let : Algebra V C := ((algebraMap k C).comp (algebraMap V k)).toAlgebra
  let : Algebra V C' := ((algebraMap k C').comp (algebraMap V k)).toAlgebra
  have _ : IsScalarTower V k C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower V k C' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  apply x₀_k.isGroupBaseChange.pointEquiv.injective
  apply Over.OverMorphism.ext
  have h_l_eq (D : Type) [CommRing D] [Algebra k D] (χ : TensorProduct V k S₁ →ₐ[k] D) :
      let : Algebra V D := ((algebraMap k D).comp (algebraMap V k)).toAlgebra
      have _ : IsScalarTower V k D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      (x₀_k.isGroupBaseChange.pointEquiv (e D χ).1).left =
        (New.specOver.map ((χ.restrictScalars V).comp
          Algebra.TensorProduct.includeRight)).left ≫ ι₁.left ≫ x_V.toFamily.left := by
    let : Algebra V D := ((algebraMap k D).comp (algebraMap V k)).toAlgebra
    have _ : IsScalarTower V k D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have h1 : x₀_k.toFamily.left = (x_V.pullbackMap hx_Vk).left ≫ x_V.toFamily.left :=
      (x_V.isGroupBaseChange.isPullback.lift_fst _ _ _).symm
    change (e D χ).1.left ≫ x₀_k.toFamily.left = _
    rw [h1, ← Category.assoc]
    have h_val : (e D χ).1 = hq_Vk.pointEquiv.symm
        (carayolIdVk (V := V) (k := k) (C := D) ≫ New.specOver.map ((χ.restrictScalars V).comp
          Algebra.TensorProduct.includeRight) ≫ ι₁) := rfl
    have h2 : (hq_Vk.pointEquiv (e D χ).1).left =
        (New.specOver.map ((χ.restrictScalars V).comp
          Algebra.TensorProduct.includeRight) ≫ ι₁).left := by
      rw [h_val, hq_Vk.pointEquiv.apply_symm_apply, Over.comp_left, Over.comp_left,
        show (carayolIdVk (V := V) (k := k) (C := D)).left = 𝟙 _ from rfl,
        Category.id_comp]
    have h3 := congrArg (· ≫ x_V.toFamily.left) h2
    rw [New.IsGroupBaseChange.pointEquiv_apply, Over.comp_left,
      Over.comp_left, Category.assoc] at h3
    exact h3
  rw [h_l_eq C' (ψ.comp φ), New.IsGroupBaseChange.pointEquiv_apply, Over.comp_left]
  change _ = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
    (x₀_k.isGroupBaseChange.pointEquiv (e C φ).1).left
  rw [h_l_eq C φ]
  have h_map : New.specOver.map (((ψ.comp φ).restrictScalars V).comp
      Algebra.TensorProduct.includeRight) =
      New.specOver.map (ψ.restrictScalars V) ≫
        New.specOver.map ((φ.restrictScalars V).comp Algebra.TensorProduct.includeRight) := by
    rw [show ((ψ.comp φ).restrictScalars V).comp Algebra.TensorProduct.includeRight =
        (ψ.restrictScalars V).comp
          ((φ.restrictScalars V).comp Algebra.TensorProduct.includeRight) from rfl,
      New.specOver.map_comp]
  change _ = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ _
  have h_l_map : (New.specOver.map (ψ.restrictScalars V)).left =
      Spec.map (CommRingCat.ofHom ψ.toRingHom) := rfl
  rw [h_map, Over.comp_left, h_l_map, Category.assoc]

omit [NumberField.IsTotallyReal F] in
/-- Finiteness of the `k`-points of the torsion subgroup scheme `CarayolTorsionFun X x₀_k wE U k`. -/
lemma carayolTorsionFun_finite {V : Type} [CommRing V] [Algebra V k]
    {S₁ : Type} [CommRing S₁] [Algebra V S₁] [Module.Finite V S₁]
    (e_k : (TensorProduct V k S₁ →ₐ[k] k) ≃ CarayolTorsionFun X x₀_k wE U k) :
    Finite (CarayolTorsionFun X x₀_k wE U k) := by
  let S₁_k := TensorProduct V k S₁
  have _ : Module.Finite k S₁_k := inferInstance
  have _ : IsArtinianRing S₁_k := isArtinian_of_tower k inferInstance
  let e_max : (S₁_k →ₐ[k] k) ↪ MaximalSpectrum S₁_k :=
    { toFun := fun φ ↦ ⟨RingHom.ker φ.toRingHom, RingHom.ker_isMaximal_of_surjective φ.toRingHom
        fun c ↦ ⟨algebraMap k S₁_k c, AlgHom.commutes φ c⟩⟩
      inj' := fun φ₁ φ₂ h ↦ by
        have hker : RingHom.ker φ₁.toRingHom = RingHom.ker φ₂.toRingHom :=
          congrArg MaximalSpectrum.asIdeal h
        apply AlgHom.ext
        intro y
        have hx : y - algebraMap k S₁_k (φ₁ y) ∈ RingHom.ker φ₁.toRingHom := by simp
        rw [hker] at hx
        have h0 : φ₂ (y - algebraMap k S₁_k (φ₁ y)) = 0 := hx
        rw [map_sub, AlgHom.commutes, sub_eq_zero] at h0
        simpa using h0.symm }
  have _ : Finite (S₁_k →ₐ[k] k) := Finite.of_injective e_max e_max.injective
  exact Finite.of_equiv (S₁_k →ₐ[k] k) e_k

end TorsionAlg

end Lib.HilbertGalois.Carayol
