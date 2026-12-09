module

public import Lib.HilbertGalois.Carayol.CarayolTangentStep2Data
public import Lib.HilbertGalois.Carayol.CarayolTangentTorsionAlg

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

def carayolIdInfToBase {k : Type} [Field k]
    {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] (ψ : C' →ₐ[k] C) :
    Over.mk (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (New.specOver k C').hom) ⟶ New.specOver k C :=
  Over.homMk (𝟙 _) (by
    rw [Category.id_comp]
    change Spec.map (CommRingCat.ofHom (algebraMap k C)) =
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k C'))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext x; exact (AlgHom.commutes ψ x).symm)

def carayolIdBaseToInf {k : Type} [Field k]
    {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] (ψ : C' →ₐ[k] C) :
    New.specOver k C ⟶ Over.mk (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (New.specOver k C').hom) :=
  Over.homMk (𝟙 _) (by
    rw [Category.id_comp]
    change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k C')) =
      Spec.map (CommRingCat.ofHom (algebraMap k C))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext x; exact AlgHom.commutes ψ x)

def carayolGInfMap {k : Type} [Field k]
    {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] (ψ : C' →ₐ[k] C) :
    Over.mk (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (New.specOver k C').hom) ⟶ New.specOver k C' :=
  Over.homMk (Spec.map (CommRingCat.ofHom ψ.toRingHom)) rfl

section TorsionTrans

variable {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
  [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
  {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
  {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
  {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
  (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ)
  {k : Type} [Field k] (x₀_k : CarayolThetaObject X (Spec (CommRingCat.of k)))
  (wE : New.FinPlace (cmCompositum F d)) (U : CarayolLocalMatrixUnits 𝒪 (wE.below F))

/-- Naturality condition for `e_S1 : ∀ C, (S₁_k →ₐ[k] C) ≃ CarayolTorsionFun X x₀_k wE U C`. -/
def CarayolTorsionNat {S₁_k : Type} [CommRing S₁_k] [Algebra k S₁_k]
    (e_S1 : ∀ (C : Type) [CommRing C] [Algebra k C], (S₁_k →ₐ[k] C) ≃ CarayolTorsionFun X x₀_k wE U C) :
    Prop :=
  ∀ {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C']
    (ψ : C →ₐ[k] C') (φ : S₁_k →ₐ[k] C),
    (e_S1 C' (ψ.comp φ)).1 = New.specOver.map ψ ≫ (e_S1 C φ).1

def carayolSpecOverToK {S₁_k : Type} [CommRing S₁_k] [Algebra k S₁_k] :
    New.specOver k S₁_k ⟶ New.specOver k k :=
  Over.homMk (New.specOver k S₁_k).hom (by
    change (New.specOver k S₁_k).hom ≫ Spec.map (𝟙 _) = _
    rw [Spec.map_id, Category.comp_id])

/-- The origin `k`-point `o₀ : S₁_k →ₐ[k] k` corresponding to `0 ∈ CarayolTorsionFun`. -/
def carayolTorsionOrigin {S₁_k : Type} [CommRing S₁_k] [Algebra k S₁_k]
    (e_S1 : ∀ (C : Type) [CommRing C] [Algebra k C], (S₁_k →ₐ[k] C) ≃ CarayolTorsionFun X x₀_k wE U C) :
    S₁_k →ₐ[k] k :=
  (e_S1 k).symm (0 : CarayolTorsionFun X x₀_k wE U k)

private lemma carayolTorsionOrigin_val {S₁_k : Type} [CommRing S₁_k] [Algebra k S₁_k]
    (e_S1 : ∀ (C : Type) [CommRing C] [Algebra k C], (S₁_k →ₐ[k] C) ≃ CarayolTorsionFun X x₀_k wE U C) :
    (e_S1 k (carayolTorsionOrigin X x₀_k wE U e_S1)).1 = 0 :=
  congrArg Subtype.val ((e_S1 k).apply_symm_apply 0)

/-- Translation endomorphism on `S₁_k` induced by adding `t ∈ CarayolTorsionFun ... k`. -/
def carayolTorsionTransHom {S₁_k : Type} [CommRing S₁_k] [Algebra k S₁_k]
    (e_S1 : ∀ (C : Type) [CommRing C] [Algebra k C], (S₁_k →ₐ[k] C) ≃ CarayolTorsionFun X x₀_k wE U C)
    (t : CarayolTorsionFun X x₀_k wE U k) : S₁_k →ₐ[k] S₁_k :=
  letI : IsAddMonHom (carayolPullbackQuatAct X x₀_k U.q₁₁) :=
    (carayolPullbackQuatAct_linear X x₀_k U.q₁₁).toIsAddMonHom
  let id_pt : CarayolTorsionFun X x₀_k wE U S₁_k := e_S1 S₁_k (AlgHom.id k S₁_k)
  let p_t : New.specOver k S₁_k ⟶ x₀_k.groupScheme := carayolSpecOverToK ≫ t.1
  (e_S1 S₁_k).symm ⟨id_pt.1 + p_t,
    fun a ha ↦ by
      rw [smul_add, id_pt.2.1 a ha, ← New.ModuleObj.comp_smul, t.2.1 a ha, AddMonObj.comp_zero, add_zero],
    by rw [AddMonObj.add_comp, id_pt.2.2, Category.assoc, t.2.2]⟩

private lemma carayolTorsionTransHom_val {S₁_k : Type} [CommRing S₁_k] [Algebra k S₁_k]
    (e_S1 : ∀ (C : Type) [CommRing C] [Algebra k C], (S₁_k →ₐ[k] C) ≃ CarayolTorsionFun X x₀_k wE U C)
    (t : CarayolTorsionFun X x₀_k wE U k) :
    (e_S1 S₁_k (carayolTorsionTransHom X x₀_k wE U e_S1 t)).1 =
      (e_S1 S₁_k (AlgHom.id k S₁_k)).1 + carayolSpecOverToK ≫ t.1 :=
  congrArg Subtype.val ((e_S1 S₁_k).apply_symm_apply _)

lemma carayolTorsionTransHom_comp {S₁_k : Type} [CommRing S₁_k] [Algebra k S₁_k]
    (e_S1 : ∀ (C : Type) [CommRing C] [Algebra k C], (S₁_k →ₐ[k] C) ≃ CarayolTorsionFun X x₀_k wE U C)
    (he_nat : CarayolTorsionNat X x₀_k wE U e_S1) (t₁ t₂ : CarayolTorsionFun X x₀_k wE U k) :
    (carayolTorsionTransHom X x₀_k wE U e_S1 t₁).comp (carayolTorsionTransHom X x₀_k wE U e_S1 t₂) =
      carayolTorsionTransHom X x₀_k wE U e_S1 (t₁ + t₂) := by
  apply (e_S1 S₁_k).injective; apply Subtype.ext
  rw [he_nat (carayolTorsionTransHom X x₀_k wE U e_S1 t₁) (carayolTorsionTransHom X x₀_k wE U e_S1 t₂),
    carayolTorsionTransHom_val X x₀_k wE U e_S1 t₂,
    carayolTorsionTransHom_val X x₀_k wE U e_S1 (t₁ + t₂)]
  set g₁ : New.specOver k S₁_k ⟶ New.specOver k S₁_k :=
    New.specOver.map (carayolTorsionTransHom X x₀_k wE U e_S1 t₁)
  have h_g1_id : g₁ ≫ (e_S1 S₁_k (AlgHom.id k S₁_k)).1 =
      (e_S1 S₁_k (carayolTorsionTransHom X x₀_k wE U e_S1 t₁)).1 := by
    have h1 := (he_nat (carayolTorsionTransHom X x₀_k wE U e_S1 t₁) (AlgHom.id k S₁_k)).symm
    rwa [AlgHom.comp_id] at h1
  have h_g1_t2 : g₁ ≫ carayolSpecOverToK (S₁_k := S₁_k) ≫ t₂.1 =
      carayolSpecOverToK (S₁_k := S₁_k) ≫ t₂.1 := by
    rw [← Category.assoc]; congr 1; exact Over.OverMorphism.ext g₁.w
  have h_add_pt : carayolSpecOverToK (S₁_k := S₁_k) ≫ (t₁ + t₂).1 =
      carayolSpecOverToK (S₁_k := S₁_k) ≫ t₁.1 + carayolSpecOverToK (S₁_k := S₁_k) ≫ t₂.1 :=
    AddMonObj.comp_add _ _ _
  rw [AddMonObj.comp_add, h_g1_id, h_g1_t2, carayolTorsionTransHom_val X x₀_k wE U e_S1 t₁, h_add_pt]
  abel

lemma carayolTorsionTransHom_zero {S₁_k : Type} [CommRing S₁_k] [Algebra k S₁_k]
    (e_S1 : ∀ (C : Type) [CommRing C] [Algebra k C], (S₁_k →ₐ[k] C) ≃ CarayolTorsionFun X x₀_k wE U C) :
    carayolTorsionTransHom X x₀_k wE U e_S1 0 = AlgHom.id k S₁_k := by
  apply (e_S1 S₁_k).injective; apply Subtype.ext
  rw [carayolTorsionTransHom_val X x₀_k wE U e_S1 0]
  change (e_S1 S₁_k (AlgHom.id k S₁_k)).1 + carayolSpecOverToK (S₁_k := S₁_k) ≫ (0 : New.specOver k k ⟶ _) = _
  rw [AddMonObj.comp_zero, add_zero]

/-- Translation `k`-algebra automorphism of `S₁_k` sending `o₀` to `t`. -/
def carayolTorsionTrans {S₁_k : Type} [CommRing S₁_k] [Algebra k S₁_k]
    (e_S1 : ∀ (C : Type) [CommRing C] [Algebra k C], (S₁_k →ₐ[k] C) ≃ CarayolTorsionFun X x₀_k wE U C)
    (he_nat : CarayolTorsionNat X x₀_k wE U e_S1) (t : S₁_k →ₐ[k] k) : S₁_k ≃ₐ[k] S₁_k :=
  AlgEquiv.ofAlgHom
    (carayolTorsionTransHom X x₀_k wE U e_S1 (e_S1 k t))
    (carayolTorsionTransHom X x₀_k wE U e_S1 (-e_S1 k t))
    (by rw [carayolTorsionTransHom_comp X x₀_k wE U e_S1 he_nat, add_neg_cancel,
      carayolTorsionTransHom_zero X x₀_k wE U e_S1])
    (by rw [carayolTorsionTransHom_comp X x₀_k wE U e_S1 he_nat, neg_add_cancel,
      carayolTorsionTransHom_zero X x₀_k wE U e_S1])

lemma carayolTorsionOrigin_comp_trans {S₁_k : Type} [CommRing S₁_k] [Algebra k S₁_k]
    (e_S1 : ∀ (C : Type) [CommRing C] [Algebra k C], (S₁_k →ₐ[k] C) ≃ CarayolTorsionFun X x₀_k wE U C)
    (he_nat : CarayolTorsionNat X x₀_k wE U e_S1) (t : S₁_k →ₐ[k] k) :
    (carayolTorsionOrigin X x₀_k wE U e_S1).comp (carayolTorsionTrans X x₀_k wE U e_S1 he_nat t).toAlgHom = t := by
  let o₀ := carayolTorsionOrigin X x₀_k wE U e_S1
  apply (e_S1 k).injective; apply Subtype.ext
  change (e_S1 k (o₀.comp (carayolTorsionTransHom X x₀_k wE U e_S1 (e_S1 k t)))).1 = (e_S1 k t).1
  rw [he_nat o₀ (carayolTorsionTransHom X x₀_k wE U e_S1 (e_S1 k t)),
    carayolTorsionTransHom_val X x₀_k wE U e_S1 (e_S1 k t)]
  set g₀ : New.specOver k k ⟶ New.specOver k S₁_k := New.specOver.map o₀
  have h_g0_id : g₀ ≫ (e_S1 S₁_k (AlgHom.id k S₁_k)).1 = 0 := by
    have h1 := (he_nat o₀ (AlgHom.id k S₁_k)).symm
    rw [AlgHom.comp_id] at h1
    change g₀ ≫ (e_S1 S₁_k (AlgHom.id k S₁_k)).1 = (e_S1 k o₀).1 at h1
    rw [h1, carayolTorsionOrigin_val X x₀_k wE U e_S1]
  have h_g0_t : g₀ ≫ carayolSpecOverToK (S₁_k := S₁_k) ≫ (e_S1 k t).1 = (e_S1 k t).1 := by
    rw [← Category.assoc]
    have h_id : g₀ ≫ carayolSpecOverToK (S₁_k := S₁_k) = 𝟙 (New.specOver k k) :=
      Over.OverMorphism.ext (g₀.w.trans (by
        change Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _
        rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]))
    rw [h_id, Category.id_comp]
  rw [AddMonObj.comp_add, h_g0_id, zero_add, h_g0_t]

lemma carayol_isInfinitesimal_of_map_eq
    {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] (ψ : C' →ₐ[k] C)
    {y : New.specOver k C' ⟶ x₀_k.groupScheme}
    (h : (0 : New.specOver k C ⟶ x₀_k.groupScheme) = New.specOver.map ψ ≫ y) :
    New.IsInfinitesimal (CommRingCat.ofHom ψ.toRingHom) y := by
  rw [New.IsInfinitesimal]; change carayolGInfMap ψ ≫ y = 0
  have h_id : carayolGInfMap ψ = carayolIdInfToBase ψ ≫ New.specOver.map ψ :=
    Over.OverMorphism.ext (Category.id_comp (Spec.map (CommRingCat.ofHom ψ.toRingHom))).symm
  rw [h_id, Category.assoc, ← h]; exact AddMonObj.comp_zero _

lemma carayol_specOver_map_comp_eq_zero
    {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] (ψ : C' →ₐ[k] C)
    {y : New.specOver k C' ⟶ x₀_k.groupScheme}
    (hy : New.IsInfinitesimal (CommRingCat.ofHom ψ.toRingHom) y) :
    New.specOver.map ψ ≫ y = 0 := by
  have h_comp : New.specOver.map ψ = carayolIdBaseToInf ψ ≫ carayolGInfMap ψ :=
    Over.OverMorphism.ext (Category.id_comp (Spec.map (CommRingCat.ofHom ψ.toRingHom))).symm
  rw [h_comp, Category.assoc, show carayolGInfMap ψ ≫ y = 0 from hy, AddMonObj.comp_zero]

lemma carayol_isInfinitesimal_of_fst_eq {y : New.specOver k (TrivSqZeroExt k k) ⟶ x₀_k.groupScheme}
    (h : (0 : CarayolTorsionFun X x₀_k wE U k).1 = New.specOver.map (TrivSqZeroExt.fstHom k k k) ≫ y) :
    New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) y :=
  carayol_isInfinitesimal_of_map_eq X x₀_k (TrivSqZeroExt.fstHom k k k) h

lemma carayol_isInfinitesimal_quatAct {C C' : CommRingCat} {ψ : C ⟶ C'}
    {t : Spec C ⟶ Spec (CommRingCat.of k)}
    {y : Over.mk t ⟶ x₀_k.groupScheme} (hy : New.IsInfinitesimal ψ y) {q : 𝒪.carrier} :
    New.IsInfinitesimal ψ (y ≫ carayolPullbackQuatAct X x₀_k q) := by
  have _ := (carayolPullbackQuatAct_linear X x₀_k q).toIsAddMonHom
  rw [New.IsInfinitesimal, ← Category.assoc, hy, AddMonObj.zero_comp]

lemma carayol_torsionYL_props {S₁_k : Type} [CommRing S₁_k] [Algebra k S₁_k]
    (e_S1 : ∀ (C : Type) [CommRing C] [Algebra k C], (S₁_k →ₐ[k] C) ≃ CarayolTorsionFun X x₀_k wE U C)
    (he_nat : CarayolTorsionNat X x₀_k wE U e_S1)
    {y_L_pt : Over.mk (New.specMap (algebraMap k (DualNumber k))) ⟶ x₀_k.groupScheme}
    (hy_L_inf : New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) y_L_pt)
    (hy_L_wE : ∀ a ∈ wE.asIdeal, a • y_L_pt = 0)
    (hy_L_q11 : y_L_pt ≫ carayolPullbackQuatAct X x₀_k U.q₁₁ = y_L_pt) (hy_L_ne0 : y_L_pt ≠ 0) :
    let y_L_alg : S₁_k →ₐ[k] TrivSqZeroExt k k := (e_S1 (TrivSqZeroExt k k)).symm ⟨y_L_pt, hy_L_wE, hy_L_q11⟩
    let o₀ := carayolTorsionOrigin X x₀_k wE U e_S1
    (TrivSqZeroExt.fstHom k k k).comp y_L_alg = o₀ ∧
    y_L_alg ≠ (Algebra.ofId k (TrivSqZeroExt k k)).comp o₀ := by
  intro y_L_alg o₀
  refine ⟨?_, fun h_eq ↦ hy_L_ne0 ?_⟩
  · apply (e_S1 k).injective; apply Subtype.ext
    rw [he_nat (TrivSqZeroExt.fstHom k k k) y_L_alg,
      show (e_S1 (TrivSqZeroExt k k) y_L_alg).1 = y_L_pt from
        congrArg Subtype.val ((e_S1 (TrivSqZeroExt k k)).apply_symm_apply _),
      carayolTorsionOrigin_val X x₀_k wE U e_S1]
    exact carayol_specOver_map_comp_eq_zero X x₀_k (TrivSqZeroExt.fstHom k k k) hy_L_inf
  · have h1 := congrArg (fun φ ↦ (e_S1 (TrivSqZeroExt k k) φ).1) h_eq
    rw [show (e_S1 (TrivSqZeroExt k k) y_L_alg).1 = y_L_pt from
        congrArg Subtype.val ((e_S1 (TrivSqZeroExt k k)).apply_symm_apply _),
      he_nat (Algebra.ofId k (TrivSqZeroExt k k)) o₀, carayolTorsionOrigin_val X x₀_k wE U e_S1] at h1
    change y_L_pt = _ ≫ (0 : New.specOver k k ⟶ x₀_k.groupScheme) at h1
    rwa [AddMonObj.comp_zero] at h1

end TorsionTrans

section TangentLe

variable [NumberField.IsTotallyReal F] {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
  [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
  {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
  {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
  {τ₀ : InfinitePlace F} [New.PrimeSevenModEight d]
  {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ}
  {hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w}
  {M : Over (Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r N_T hw)))}
  {X' : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH M.left
    (M.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw)))}
  {ηn : Spec (CommRingCat.of ℂ) ⟶ M.left} {z : UpperHalfPlane}
  {wE : New.FinPlace (cmCompositum F d)} {U : CarayolLocalMatrixUnits 𝒪 (wE.below F)}
  {b : ℤ} {k : Type} [Field k]
  {x₀_k' : CarayolThetaObject X' (Spec (CommRingCat.of k))}
  {ρ₀_k : 𝓞 (cmCompositum F d) →+* k}
  {τ_k : CarayolThetaObject X' (Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))))}

private lemma carayol_torsionAlg_log_eq_zero
    (st2 : CarayolStep2Data τ₀ X' ηn z wE U b k x₀_k' ρ₀_k τ_k)
    (hker_ρk : RingHom.ker ρ₀_k = wE.asIdeal) (hb_ρk : ρ₀_k (carayolHalfInt F d - b) = 0)
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (y : CarayolTorsionFun X' x₀_k' wE U (TrivSqZeroExt k k))
    (hy_inf : New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) y.1)
    (hlog0 : (New.tangentCoords st2.z_k
      (((star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) • y.1) ≫
        carayolPullbackQuatAct X' x₀_k' U.q₁₁) st2.k₁).snd = 0) : y.1 = 0 := by
  let E := cmCompositum F d; let β := carayolHalfInt F d; let βstar := star β - (b : 𝓞 E)
  have h_ht_triv : Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k))) ≫
      𝟙 (Spec (CommRingCat.of k)) = (New.specOver k (TrivSqZeroExt k k)).hom := Category.comp_id _
  have hy_lin : New.tangentCoords st2.z_k ((βstar • y.1) ≫ carayolPullbackQuatAct X' x₀_k' U.q₁₁) =
      ((fun i ↦ (algebraMap k (TrivSqZeroExt k k)) (st2.ξ₁₀ i)) ⬝ᵥ New.tangentCoords st2.z_k y.1) •
        (fun i ↦ (algebraMap k (TrivSqZeroExt k k)) (st2.X₁₀ i)) := by
    have h_sm := ((st2.hlie_k.2 h_ht_triv).2 hy_inf).1 βstar
    have h_q := st2.hmD_k_act h_ht_triv (hy_inf.smul βstar) U.q₁₁
    change New.tangentCoords st2.z_k ((βstar • y.1) ≫ carayolPullbackQuatAct X' x₀_k' U.q₁₁) = _ at h_q
    rw [h_q, h_sm, Matrix.mulVec_mulVec, ← Matrix.map_mul, st2.h_mat_red]
    ext1 i; simp [Matrix.vecMulVec, Matrix.mulVec, dotProduct, Finset.sum_mul, map_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hdot0 : (fun i ↦ (algebraMap k (TrivSqZeroExt k k)) (st2.ξ₁₀ i)) ⬝ᵥ
      New.tangentCoords st2.z_k y.1 = 0 := by
    have h_k1 := congrArg TrivSqZeroExt.snd (congrFun hy_lin st2.k₁)
    change _ = _ at h_k1; rw [hlog0] at h_k1
    have h_fst0 : ((fun i ↦ algebraMap k (TrivSqZeroExt k k) (st2.ξ₁₀ i)) ⬝ᵥ
        New.tangentCoords st2.z_k y.1).fst = 0 := by
      simp only [dotProduct, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul,
        TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h_fst := New.IsEtaleChart.map_tangentCoords_eq_zero (z := st2.z_k) st2.h_in_k_eps hy_inf j
      change (New.tangentCoords st2.z_k y.1 j).fst = 0 at h_fst; rw [h_fst, mul_zero]
    have h_snd0 : ((fun i ↦ algebraMap k (TrivSqZeroExt k k) (st2.ξ₁₀ i)) ⬝ᵥ
        New.tangentCoords st2.z_k y.1).snd = 0 := by
      have hmul : ((fun i ↦ algebraMap k (TrivSqZeroExt k k) (st2.ξ₁₀ i)) ⬝ᵥ
          New.tangentCoords st2.z_k y.1).snd * st2.X₁₀ st2.k₁ = 0 := by
        simpa [TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_mul,
          TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl] using h_k1.symm
      exact st2.hX₁₀_unit.mul_left_eq_zero.mp hmul
    exact TrivSqZeroExt.ext h_fst0 h_snd0
  rw [hdot0, zero_smul] at hy_lin
  have h_bstar_0 : (βstar • y.1) ≫ carayolPullbackQuatAct X' x₀_k' U.q₁₁ = 0 :=
    st2.hlie_k.isEtaleChart.eq_zero_of_tangentCoords_eq_zero st2.h_in_k_eps
      (carayol_isInfinitesimal_quatAct X' x₀_k' (hy_inf.smul βstar)) hy_lin
  have h_sc : (βstar • y.1) ≫ carayolPullbackQuatAct X' x₀_k' U.q₁₁ =
      βstar • (y.1 ≫ carayolPullbackQuatAct X' x₀_k' U.q₁₁) :=
    (carayolPullbackQuatAct_linear X' x₀_k' U.q₁₁).smul_comp βstar y.1
  rw [h_sc, y.2.2] at h_bstar_0
  have h_beta_0 : (β - (b : 𝓞 E)) • y.1 = 0 := y.2.1 _ (hker_ρk ▸ hb_ρk)
  obtain ⟨u_c, v_c, huv_c⟩ := hcop
  calc y.1 = (1 : 𝓞 E) • y.1 := (one_smul _ _).symm
    _ = (u_c * (β - b) + v_c * βstar) • y.1 := by rw [huv_c]
    _ = u_c • ((β - b) • y.1) + v_c • (βstar • y.1) := by rw [add_smul, mul_smul, mul_smul]
    _ = 0 := by rw [h_beta_0, h_bstar_0, smul_zero, smul_zero, add_zero]

/-- Tangent space of `S₁_k` at `o₀` has dimension `≤ 1`: any two tangent vectors `ψ₁, ψ₂` with
`ψ₂ ≠ 0` are proportional. -/
lemma carayol_torsionAlg_tangent_le_one
    (st2 : CarayolStep2Data τ₀ X' ηn z wE U b k x₀_k' ρ₀_k τ_k)
    (hker_ρk : RingHom.ker ρ₀_k = wE.asIdeal) (hb_ρk : ρ₀_k (carayolHalfInt F d - b) = 0)
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    {S₁_k : Type} [CommRing S₁_k] [Algebra k S₁_k]
    (e_S1 : ∀ (C : Type) [CommRing C] [Algebra k C], (S₁_k →ₐ[k] C) ≃ CarayolTorsionFun X' x₀_k' wE U C)
    (he_nat : CarayolTorsionNat X' x₀_k' wE U e_S1) :
    let o₀ := carayolTorsionOrigin X' x₀_k' wE U e_S1
    ∀ ψ₁ ψ₂ : S₁_k →ₐ[k] TrivSqZeroExt k k,
      (TrivSqZeroExt.fstHom k k k).comp ψ₁ = o₀ → (TrivSqZeroExt.fstHom k k k).comp ψ₂ = o₀ →
      ψ₂ ≠ (Algebra.ofId k (TrivSqZeroExt k k)).comp o₀ →
      ∃ c : k, ∀ x : S₁_k, (ψ₁ x).snd = c * (ψ₂ x).snd := by
  intro o₀ ψ₁ ψ₂ hψ₁ hψ₂ hψ₂_ne
  let E := cmCompositum F d; let β := carayolHalfInt F d
  let y₁ := e_S1 (TrivSqZeroExt k k) ψ₁; let y₂ := e_S1 (TrivSqZeroExt k k) ψ₂
  have h_inf_of_comp {ψ : S₁_k →ₐ[k] TrivSqZeroExt k k}
      (hψ : (TrivSqZeroExt.fstHom k k k).comp ψ = o₀) :
      New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)
        (e_S1 (TrivSqZeroExt k k) ψ).1 := by
    have h1 := he_nat (TrivSqZeroExt.fstHom k k k) ψ
    rw [hψ, carayolTorsionOrigin_val X' x₀_k' wE U e_S1] at h1
    exact carayol_isInfinitesimal_of_fst_eq X' x₀_k' wE U h1
  have hy₁_inf := h_inf_of_comp hψ₁; have hy₂_inf := h_inf_of_comp hψ₂
  let βstar := star β - (b : 𝓞 E)
  let log_k : (New.specOver k (TrivSqZeroExt k k) ⟶ x₀_k'.groupScheme) → k :=
    fun y ↦ (New.tangentCoords st2.z_k ((βstar • y) ≫ carayolPullbackQuatAct X' x₀_k' U.q₁₁) st2.k₁).snd
  have h_ht_triv : Spec.map (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k))) ≫
      𝟙 (Spec (CommRingCat.of k)) = (New.specOver k (TrivSqZeroExt k k)).hom := Category.comp_id _
  have hlog_y2_ne : log_k y₂.1 ≠ 0 := fun h0 ↦ by
    apply hψ₂_ne
    have hy2_0 := carayol_torsionAlg_log_eq_zero st2 hker_ρk hb_ρk hcop y₂ hy₂_inf h0
    apply (e_S1 (TrivSqZeroExt k k)).injective; apply Subtype.ext
    change y₂.1 = (e_S1 (TrivSqZeroExt k k) _).1
    rw [he_nat (Algebra.ofId k (TrivSqZeroExt k k)) o₀, carayolTorsionOrigin_val X' x₀_k' wE U e_S1]
    change y₂.1 = _ ≫ (0 : New.specOver k k ⟶ x₀_k'.groupScheme); rw [AddMonObj.comp_zero, hy2_0]
  let c₀ : k := log_k y₁.1 / log_k y₂.1
  let sc : TrivSqZeroExt k k →ₐ[k] TrivSqZeroExt k k := TrivSqZeroExt.map (c₀ • LinearMap.id)
  let ψ₂' : S₁_k →ₐ[k] TrivSqZeroExt k k := sc.comp ψ₂; let y₂' := e_S1 (TrivSqZeroExt k k) ψ₂'
  have h_diff_0 : y₁.1 - y₂'.1 = 0 := by
    have h2'_inf : New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) y₂'.1 :=
      h_inf_of_comp (AlgHom.ext fun y_s ↦ by
        change (sc (ψ₂ y_s)).fst = o₀ y_s
        rw [show (sc (ψ₂ y_s)).fst = (ψ₂ y_s).fst from TrivSqZeroExt.fst_map _ _]
        exact AlgHom.congr_fun hψ₂ y_s)
    have h_sub_inf : New.IsInfinitesimal
        (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) (y₁.1 - y₂'.1) := by
      rw [New.IsInfinitesimal, AddGrpObj.comp_sub, hy₁_inf, h2'_inf, sub_self]
    refine carayol_torsionAlg_log_eq_zero st2 hker_ρk hb_ρk hcop (y₁ - y₂') h_sub_inf ?_
    have h_tc_sub : New.tangentCoords st2.z_k
          ((βstar • (y₁.1 - y₂'.1)) ≫ carayolPullbackQuatAct X' x₀_k' U.q₁₁) =
        New.tangentCoords st2.z_k ((βstar • y₁.1) ≫ carayolPullbackQuatAct X' x₀_k' U.q₁₁) -
          New.tangentCoords st2.z_k ((βstar • y₂'.1) ≫ carayolPullbackQuatAct X' x₀_k' U.q₁₁) := by
      have _ := (carayolPullbackQuatAct_linear X' x₀_k' U.q₁₁).toIsAddMonHom
      have h_add := st2.hlie_k.tangentCoords_add h_ht_triv
        (carayol_isInfinitesimal_quatAct X' x₀_k' (h_sub_inf.smul βstar) (q := U.q₁₁))
        (carayol_isInfinitesimal_quatAct X' x₀_k' (h2'_inf.smul βstar) (q := U.q₁₁))
      rw [← AddMonObj.add_comp, ← smul_add, sub_add_cancel] at h_add
      exact eq_sub_of_add_eq h_add.symm
    have h_log_sub : log_k (y₁.1 - y₂'.1) = log_k y₁.1 - log_k y₂'.1 := by dsimp only [log_k]; rw [h_tc_sub]; rfl
    have h_nat_y2' : y₂'.1 = New.specOver.map sc ≫ y₂.1 := he_nat sc ψ₂
    have h_nat_log : log_k y₂'.1 = c₀ * log_k y₂.1 := by
      dsimp only [log_k]
      have h_comp_q : (βstar • y₂'.1) ≫ carayolPullbackQuatAct X' x₀_k' U.q₁₁ =
          New.specOver.map sc ≫ ((βstar • y₂.1) ≫ carayolPullbackQuatAct X' x₀_k' U.q₁₁) := by
        rw [h_nat_y2', ← New.ModuleObj.comp_smul, Category.assoc]
      rw [h_comp_q, New.IsEtaleChart.tangentCoords_comp (st2.hlie_k.2 h_ht_triv).1
        (carayol_isInfinitesimal_quatAct X' x₀_k' (hy₂_inf.smul βstar) (q := U.q₁₁))
        (New.specOver.map sc) (rfl : (New.specOver.map sc).left = Spec.map (CommRingCat.ofHom sc.toRingHom))]
      change (sc (New.tangentCoords st2.z_k
        ((βstar • y₂.1) ≫ carayolPullbackQuatAct X' x₀_k' U.q₁₁) st2.k₁)).snd = _; simp [sc]
    change log_k (y₁ - y₂').1 = 0
    rw [CarayolTorsionFun.coe_sub, h_log_sub, h_nat_log, div_mul_cancel₀ _ hlog_y2_ne, sub_self]
  have hψ_eq : ψ₁ = ψ₂' := (e_S1 (TrivSqZeroExt k k)).injective (Subtype.ext (sub_eq_zero.mp h_diff_0))
  exact ⟨c₀, fun x ↦ by simpa [ψ₂', sc] using congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hψ_eq x)⟩

end TangentLe

end Lib.HilbertGalois.Carayol
