module
public import Lib.HilbertGalois.Carayol.CarayolTangentDeformMap
import Lib.HilbertGalois.Carayol.CarayolTangentDrinfeldAux
import Lib.HilbertGalois.Carayol.CarayolTangentRankOne
import Lib.Shimura.Deformation.TangentCount
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.RingTheory.TrivSqZeroExt
@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix
namespace Lib.HilbertGalois.Carayol
namespace CarayolStep5Ctx

section
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
  {D : QuatAlg F} {τ₀ : InfinitePlace F} {𝒪 : D.QuatOrder} {d : ℕ} [New.PrimeSevenModEight d]
  [IsCMField (cmCompositum F d)] {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ}
  {hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w} {H : Type} [AddCommGroup H] [Finite H]
  {Lg : AddSubgroup H} {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
  {inclH : H →+ Lev} {M : Over (Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r N_T hw)))}
  {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH M.left
    (M.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw)))}
  {ηn : Spec (CommRingCat.of ℂ) ⟶ M.left} {z : UpperHalfPlane}
  {wE : New.FinPlace (cmCompositum F d)} {U : CarayolLocalMatrixUnits 𝒪 (wE.below F)}
  {b : ℤ} {k : Type} [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime]
  {x₀_k : CarayolThetaObject X (Spec (CommRingCat.of k))} {ρ₀_k : 𝓞 (cmCompositum F d) →+* k}
  {τ_k : CarayolThetaObject X (Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))))}
  (ctx : CarayolStep5Ctx τ₀ X ηn z wE U b k x₀_k ρ₀_k τ_k)

private lemma finite_B : Module.Finite k ctx.B := by
  classical
  have h_step (n : ℕ) : ∀ r : ctx.B, ∃ (c : Fin n → k) (q : ctx.B),
      r = (∑ j : Fin n, c j • ctx.τ_B ^ (j : ℕ)) + ctx.τ_B ^ n * q := by
    induction n with
    | zero => intro r; exact ⟨Fin.elim0, r, by simp [Fin.sum_univ_zero]⟩
    | succ m ih =>
      intro r; obtain ⟨c, q, hq⟩ := ih r
      obtain ⟨q', hq'⟩ := ctx.hτ_dvd (q - (ctx.s_B q).fst • 1) (by simp)
      refine ⟨Fin.snoc c (ctx.s_B q).fst, q', ?_⟩
      rw [hq]; nth_rw 1 [eq_add_of_sub_eq hq']
      rw [mul_add, Algebra.mul_smul_comm, mul_one, ← mul_assoc, ← pow_succ, Fin.sum_univ_castSucc]
      simp [Fin.snoc]; abel
  have h_sp : Submodule.span k (Finset.univ.image (fun j : Fin ctx.N ↦ ctx.τ_B ^ (j : ℕ)) : Set ctx.B) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun r ↦ ?_
    obtain ⟨c, q, hr⟩ := h_step ctx.N r; rw [hr, ctx.hτ_pow, zero_mul, add_zero]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have : Module.Finite k (⊤ : Submodule k ctx.B) := Module.Finite.iff_fg.mpr ⟨_, h_sp⟩
  exact Module.Finite.equiv Submodule.topEquiv

omit [IsAlgClosed k] [Fact (ringChar k).Prime] in
private lemma quatAct_k_ideal_kill {C : Type} [CommRing C] [Algebra k C]
    {y : New.specOver k C ⟶ x₀_k.groupScheme} (hy : ∀ a ∈ wE.asIdeal, a • y = 0)
    {q : 𝒪.carrier} (hq : MemQuatOrderIdeal 𝒪 (wE.below F).asIdeal q) :
    y ≫ (Over.pullback x₀_k).map (X.quatAct q) = 0 := by
  have hquat := carayol_pullback_quatAct_laws X x₀_k
  let quatAct_k : 𝒪.carrier → (x₀_k.groupScheme ⟶ x₀_k.groupScheme) :=
    fun r ↦ (Over.pullback x₀_k).map (X.quatAct r)
  have hq_lin (q) : New.IsLinear (quatAct_k q) := hquat.1 q
  have hq_add (q₁ q₂) : quatAct_k (q₁ + q₂) = quatAct_k q₁ + quatAct_k q₂ := hquat.2.1 q₁ q₂
  have hq_mul (q₁ q₂) : quatAct_k (q₁ * q₂) = quatAct_k q₂ ≫ quatAct_k q₁ := hquat.2.2.1 q₁ q₂
  obtain ⟨s_q, hs_mem, rfl⟩ := hq
  let f_w : 𝒪.carrier →+ (New.specOver k C ⟶ x₀_k.groupScheme) :=
    AddMonoidHom.mk' (fun r ↦ y ≫ quatAct_k r) fun q₁ q₂ ↦ by rw [hq_add, AddMonObj.comp_add]
  change f_w (∑ p ∈ s_q, _) = 0; rw [map_sum]
  exact Finset.sum_eq_zero fun p hp ↦ by
    have hp1 : (algebraMap (𝓞 F) (𝓞 (cmCompositum F d))) p.1 ∈ wE.asIdeal :=
      (New.FinPlace.mem_comap (f := algebraMap F _)).mp (hs_mem p hp)
    change y ≫ quatAct_k (_ * p.2) = 0
    rw [hq_mul, ← Category.assoc, show quatAct_k ⟨algebraMap F _ _, _⟩ = _ from hquat.2.2.2.2.1 p.1,
      New.ModuleObj.comp_smul, Category.comp_id, ← (hq_lin p.2).smul_comp, hy _ hp1, AddMonObj.zero_comp]

private lemma dual_pt_inf {v : New.specOver k (DualNumber k) ⟶ x₀_k.groupScheme}
    (hv : New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) v) :
    New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)
      (ctx.hq_k_gbc.pointEquiv v) := by
  let fst_dual := CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom
  let s := New.Variety.sqZeroReduction k (Module.Dual k (Fin 2 → k))
  let T_red : Over (Spec (CommRingCat.of k)) := Over.mk (Spec.map fst_dual ≫ (New.specOver k (DualNumber k)).hom)
  let inc : T_red ⟶ New.specOver k (DualNumber k) := Over.homMk (Spec.map fst_dual) rfl
  let ι : Over.mk (Spec.map fst_dual ≫ ((Over.map s).obj (New.specOver k (DualNumber k))).hom) ⟶ (Over.map s).obj T_red :=
    Over.homMk (𝟙 _) (by simp [T_red])
  have h_fac : (Over.homMk (Spec.map fst_dual) rfl :
      Over.mk (Spec.map fst_dual ≫ ((Over.map s).obj (New.specOver k (DualNumber k))).hom) ⟶
        (Over.map s).obj (New.specOver k (DualNumber k))) = ι ≫ (Over.map s).map inc :=
    Over.OverMorphism.ext (by simp [ι, inc])
  rw [New.IsInfinitesimal, h_fac, Category.assoc]
  have h_eq : (Over.map s).map inc ≫ ctx.hq_k_gbc.pointEquiv v = 0 := by
    rw [New.IsGroupBaseChange.pointEquiv_apply, ← Category.assoc, ← Functor.map_comp, hv,
      ← New.IsGroupBaseChange.pointEquiv_apply]
    exact ctx.hq_k_gbc.pointEquiv.map_zero
  rw [h_eq, AddMonObj.comp_zero]

private lemma dual_pt_eq_of_omega {u₁ u₂ : carayolT₁Submodule X wE U k x₀_k (DualNumber k)}
    (hu₁ : New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) u₁.1)
    (hu₂ : New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) u₂.1)
    (hω : ctx.st2.ω₁ (ctx.hq_k_gbc.pointEquiv u₁.1) =
      ctx.st2.ω₁ (ctx.hq_k_gbc.pointEquiv u₂.1)) : u₁ = u₂ := by
  let E := cmCompositum F d
  let βstar := star (carayolHalfInt F d) - (b : 𝓞 E)
  let hquat_k := carayol_pullback_quatAct_laws X x₀_k
  let hquat_τ := carayol_pullback_quatAct_laws X τ_k
  let quatAct_k : 𝒪.carrier → (x₀_k.groupScheme ⟶ x₀_k.groupScheme) := fun r ↦ (Over.pullback x₀_k).map (X.quatAct r)
  let quatAct_τ : 𝒪.carrier → (τ_k.groupScheme ⟶ τ_k.groupScheme) := fun r ↦ (Over.pullback τ_k).map (X.quatAct r)
  have hqk_mul (q₁ q₂) : quatAct_k (q₁ * q₂) = quatAct_k q₂ ≫ quatAct_k q₁ := hquat_k.2.2.1 q₁ q₂
  let fst_dual := CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom
  have h_isSq_dual : New.IsSqZeroExt fst_dual := New.isSqZeroExt_fstHom
  let diff := u₁ - u₂
  have hdiff_inf : New.IsInfinitesimal fst_dual diff.1 := by
    rw [New.IsInfinitesimal, show diff.1 = u₁.1 - u₂.1 from rfl, AddGrpObj.comp_sub, hu₁, hu₂, sub_self]
  have hdiff_τ_inf := ctx.dual_pt_inf hdiff_inf
  have hω_diff_0 : ctx.st2.ω₁ (ctx.hq_k_gbc.pointEquiv diff.1) = 0 := by
    have h_add := (ctx.st2.hω₁ hdiff_τ_inf).2.2.1 (ctx.dual_pt_inf hu₂)
    rw [← map_add, show diff.1 + u₂.1 = u₁.1 from sub_add_cancel u₁.1 u₂.1, hω] at h_add
    exact add_eq_right.mp h_add.symm
  have hq12_diff : diff.1 ≫ quatAct_k U.q₁₂ = 0 := by
    have h0 : diff.1 ≫ quatAct_k (U.q₁₂ * U.q₁₁) = 0 :=
      quatAct_k_ideal_kill (X := X) (x₀_k := x₀_k) diff.2.1 (carayol_quat_ideal_relations 𝒪 U).1
    rwa [hqk_mul, ← Category.assoc, diff.2.2] at h0
  have hω_q12_0 : ctx.st2.ω₁ (ctx.hq_k_gbc.pointEquiv diff.1 ≫ quatAct_τ U.q₁₂) = 0 := by
    have h_comm : ctx.hq_k_gbc.pointEquiv diff.1 ≫ quatAct_τ U.q₁₂ =
        ctx.hq_k_gbc.pointEquiv (diff.1 ≫ quatAct_k U.q₁₂) := by
      apply τ_k.isGroupBaseChange.pointEquiv.injective
      change τ_k.isGroupBaseChange.pointEquiv (ctx.hq_k_gbc.pointEquiv diff.1 ≫ quatAct_τ U.q₁₂) = _
      rw [hquat_τ.2.2.2.2.2]
      apply Over.OverMorphism.ext
      have h_pb : ∀ v : New.specOver k (DualNumber k) ⟶ x₀_k.groupScheme,
          (τ_k.isGroupBaseChange.pointEquiv (ctx.hq_k_gbc.pointEquiv v)).left =
            (x₀_k.isGroupBaseChange.pointEquiv v).left := fun v ↦ by
        have hp := congrArg CommaMorphism.left (τ_k.isGroupBaseChange.pointEquiv.apply_symm_apply
          (Over.homMk (U := (Over.map τ_k).obj ((Over.map (New.Variety.sqZeroReduction k
            (Module.Dual k (Fin 2 → k)))).obj x₀_k.groupScheme)) (V := X.total)
            x₀_k.toFamily.left (by simp only [Over.map_obj_hom, Category.assoc, ctx.hred_k, x₀_k.toFamily.w])))
        simp only [New.IsGroupBaseChange.pointEquiv_apply, Over.comp_left] at hp ⊢
        change (τ_k.pullbackMap ctx.hred_k).left ≫ τ_k.toFamily.left = _ at hp
        change _ ≫ (τ_k.pullbackMap ctx.hred_k).left ≫ τ_k.toFamily.left = _
        rw [hp]; rfl
      have h1 := congrArg Over.Hom.left (hquat_k.2.2.2.2.2 diff.1 U.q₁₂)
      rw [Over.comp_left] at h1
      rw [Over.comp_left, h_pb, h_pb, h1]
    rw [h_comm, hq12_diff, map_zero, ctx.st2.hω₁_def, smul_zero]
    have := (hquat_τ.1 U.q₁₁).toIsAddMonHom
    change New.tangentCoords ctx.st2.z_τ ((0 : _ ⟶ τ_k.groupScheme) ≫ quatAct_τ U.q₁₁) ctx.st2.k₁ = 0
    rw [AddMonObj.zero_comp, ctx.st2.hω₁_zero (ψ := fst_dual)]; rfl
  have h_bstar : βstar • diff = 0 := Subtype.ext <| by
    change βstar • diff.1 = 0
    apply ctx.hq_k_gbc.pointEquiv.injective; rw [map_smul, map_zero]
    exact (ctx.st2.hω₁ hdiff_τ_inf).2.1 hω_diff_0 hω_q12_0
  have h_beta : (carayolHalfInt F d - (b : 𝓞 E)) • diff = 0 := Subtype.ext <|
    diff.2.1 _ (by rw [← ctx.hker_ρk, RingHom.mem_ker]; exact ctx.hb_ρk)
  obtain ⟨u_c, v_c, huv_c⟩ := ctx.hcop
  have hdiff_0 : diff = 0 := calc
    diff = (1 : 𝓞 E) • diff := (one_smul _ _).symm
    _ = (u_c * (carayolHalfInt F d - b) + v_c * βstar) • diff := by rw [huv_c]
    _ = u_c • ((carayolHalfInt F d - (b : 𝓞 E)) • diff) + v_c • (βstar • diff) := by rw [add_smul, mul_smul, mul_smul]
    _ = 0 := by rw [h_beta, h_bstar, smul_zero, smul_zero, add_zero]
  exact sub_eq_zero.mp hdiff_0

private noncomputable def pow_scPt (c' : k) : carayolT₁Submodule X wE U k x₀_k (DualNumber k) :=
  ctx.h_e_S1 (DualNumber k) ((TrivSqZeroExt.map (c' • (LinearMap.id : k →ₗ[k] k))).comp ctx.y_L_alg)

private lemma pow_scPt_nat (c' : k) : (ctx.pow_scPt c').1 =
    New.specOver.map (TrivSqZeroExt.map (c' • (LinearMap.id : k →ₗ[k] k))) ≫ ctx.st2.y_L_pt := by
  have h1 := ctx.e_S1_nat (TrivSqZeroExt.map (c' • (LinearMap.id : k →ₗ[k] k))) ctx.y_L_alg
  rwa [show (ctx.h_e_S1 (DualNumber k) ctx.y_L_alg).1 = ctx.st2.y_L_pt from
    congrArg Subtype.val ((ctx.h_e_S1 (DualNumber k)).apply_symm_apply _)] at h1

private lemma pow_scPt_inf (c' : k) :
    New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) (ctx.pow_scPt c').1 := by
  let fst_dual := CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom
  rw [ctx.pow_scPt_nat c', New.IsInfinitesimal]
  have h_eq : Spec.map fst_dual ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map (c' • (LinearMap.id : k →ₗ[k] k))).toRingHom) =
      Spec.map fst_dual := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext x <;> simp
  refine Over.OverMorphism.ext ?_
  change Spec.map fst_dual ≫ (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map (c' • (LinearMap.id : k →ₗ[k] k))).toRingHom) ≫
    ctx.st2.y_L_pt.left) = (0 : Over.mk _ ⟶ x₀_k.groupScheme).left
  rw [← Category.assoc, h_eq]; exact congrArg CommaMorphism.left ctx.st2.hy_L_inf
private lemma pow_scPt_tc (c' : k) :
    New.tangentCoords ctx.st2.z_k (ctx.pow_scPt c').1 = fun j ↦ (0, c' * ctx.st2.X₁₀ j) := by
  rw [ctx.pow_scPt_nat c', New.IsEtaleChart.tangentCoords_comp ctx.st2.h_in_k_eps ctx.st2.hy_L_inf
    (New.specOver.map (TrivSqZeroExt.map (c' • (LinearMap.id : k →ₗ[k] k)))) rfl, ctx.st2.hy_L_coords]
  ext1 j; apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
private noncomputable def pow_L_tan : k →+ carayolT₁Submodule X wE U k x₀_k (DualNumber k) :=
  { toFun := ctx.pow_scPt
    map_zero' := Subtype.ext <| by
      have h0 : (TrivSqZeroExt.map ((0 : k) • (LinearMap.id : k →ₗ[k] k))).comp ctx.y_L_alg = (Algebra.ofId k (DualNumber k)).comp ctx.o₀ := by
        ext x <;> simp [y_L_alg, ← AlgHom.congr_fun ctx.hy_L_fst x, TrivSqZeroExt.algebraMap_eq_inl]
      change (ctx.pow_scPt 0).1 = 0
      rw [show ctx.pow_scPt 0 = ctx.h_e_S1 (DualNumber k) _ from rfl, h0, ctx.e_S1_nat (Algebra.ofId k (DualNumber k)) ctx.o₀, ctx.ho₀, AddMonObj.comp_zero]
    map_add' := fun a₁ a₂ ↦ Subtype.ext <| by
      let fst_dual := CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom
      let y1 : Over.mk (New.specOver k (DualNumber k)).hom ⟶ x₀_k.groupScheme := (ctx.pow_scPt a₁).1
      let y2 : Over.mk (New.specOver k (DualNumber k)).hom ⟶ x₀_k.groupScheme := (ctx.pow_scPt a₂).1
      let y12 : Over.mk (New.specOver k (DualNumber k)).hom ⟶ x₀_k.groupScheme := (ctx.pow_scPt (a₁ + a₂)).1
      have h_sub_inf : New.IsInfinitesimal fst_dual (y12 - (y1 + y2)) := by
        rw [New.IsInfinitesimal, AddGrpObj.comp_sub, AddMonObj.comp_add, ctx.pow_scPt_inf (a₁ + a₂), ctx.pow_scPt_inf a₁, ctx.pow_scPt_inf a₂, add_zero, sub_self]
      have h_sum_inf : New.IsInfinitesimal fst_dual (y1 + y2) := by
        rw [New.IsInfinitesimal, AddMonObj.comp_add, ctx.pow_scPt_inf a₁, ctx.pow_scPt_inf a₂, add_zero]
      apply sub_eq_zero.mp; apply ctx.st2.hlie_k.1.eq_zero_of_tangentCoords_eq_zero ctx.st2.h_in_k_eps h_sub_inf
      have h_ht : Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ≫ 𝟙 (Spec (CommRingCat.of k)) =
          (New.specOver k (DualNumber k)).hom := Category.comp_id _
      have h_add := ctx.st2.hlie_k.tangentCoords_add h_ht h_sub_inf h_sum_inf
      rw [sub_add_cancel, ctx.st2.hlie_k.tangentCoords_add h_ht (ctx.pow_scPt_inf a₁) (ctx.pow_scPt_inf a₂),
        ctx.pow_scPt_tc, ctx.pow_scPt_tc, ctx.pow_scPt_tc] at h_add
      have h_eq_rhs : (fun j ↦ (0, (a₁ + a₂) * ctx.st2.X₁₀ j) : Fin (carayolAbelianDim F) → DualNumber k) =
          (fun j ↦ (0, a₁ * ctx.st2.X₁₀ j)) + (fun j ↦ (0, a₂ * ctx.st2.X₁₀ j)) := by ext j <;> simp [add_mul]
      rw [h_eq_rhs] at h_add; exact right_eq_add.mp h_add }

private lemma pow_hω_sc (c' : k) :
    ctx.st2.ω₁ (ctx.hq_k_gbc.pointEquiv (ctx.pow_scPt c').1) =
      TrivSqZeroExt.map (c' • LinearMap.id) (ctx.st2.ω₁ (ctx.hq_k_gbc.pointEquiv ctx.st2.y_L_pt)) := by
  let t_L := (Over.map (New.Variety.sqZeroReduction k (Module.Dual k (Fin 2 → k)))).obj (New.specOver k (DualNumber k))
  let mkG : Over.mk t_L.hom ⟶ Over.mk t_L.hom :=
    Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map (c' • (LinearMap.id : k →ₗ[k] k))).toRingHom)) (by
      have h1 : CommRingCat.ofHom (algebraMap k (DualNumber k)) ≫
          CommRingCat.ofHom (TrivSqZeroExt.map (c' • (LinearMap.id : k →ₗ[k] k))).toRingHom =
          CommRingCat.ofHom (algebraMap k (DualNumber k)) := by
        rw [← CommRingCat.ofHom_comp]; congr 1; exact RingHom.ext fun x ↦ (TrivSqZeroExt.map (c' • (LinearMap.id : k →ₗ[k] k))).commutes x
      change (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map (c' • (LinearMap.id : k →ₗ[k] k))).toRingHom) ≫
        New.specMap (algebraMap k (DualNumber k))) ≫ New.Variety.sqZeroReduction k _ =
        New.specMap (algebraMap k (DualNumber k)) ≫ New.Variety.sqZeroReduction k _
      rw [New.specMap, ← Spec.map_comp, h1])
  have h_eq : ctx.hq_k_gbc.pointEquiv (ctx.pow_scPt c').1 = mkG ≫ ctx.hq_k_gbc.pointEquiv ctx.st2.y_L_pt := by
    apply Over.OverMorphism.ext; simp only [Over.comp_left, New.IsGroupBaseChange.pointEquiv_apply]
    rw [ctx.pow_scPt_nat c', Functor.map_comp, Over.comp_left, Category.assoc]; rfl
  rw [h_eq]; exact (ctx.st2.hω₁ (ctx.dual_pt_inf ctx.st2.hy_L_inf)).2.2.2.2 mkG rfl

private lemma pow_L_tan_smul (a : 𝓞 (cmCompositum F d)) (m : k) :
    a • ctx.pow_L_tan m = ctx.pow_L_tan (ρ₀_k a * m) := by
  refine dual_pt_eq_of_omega ctx ((ctx.pow_scPt_inf m).smul a) (ctx.pow_scPt_inf (ρ₀_k a * m)) ?_
  have h_pre : Spec.preimage ((New.specOver k (DualNumber k)).hom ≫ New.Variety.sqZeroReduction k (Module.Dual k (Fin 2 → k)))
      (ctx.st2.ρ_τ a) = algebraMap k (DualNumber k) (ρ₀_k a) := by
    simp only [New.specOver, Spec.preimage_comp, Spec.preimage_map,
      CommRingCat.hom_comp, RingHom.comp_apply, ctx.st2.hρ_τ_eq]
    apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  have h_fst0 : (ctx.st2.ω₁ (ctx.hq_k_gbc.pointEquiv ctx.st2.y_L_pt)).fst = 0 :=
    (ctx.st2.hω₁ (ctx.dual_pt_inf ctx.st2.hy_L_inf)).2.2.2.1
  change ctx.st2.ω₁ (ctx.hq_k_gbc.pointEquiv (a • (ctx.pow_scPt m).1)) = ctx.st2.ω₁ (ctx.hq_k_gbc.pointEquiv (ctx.pow_scPt (ρ₀_k a * m)).1)
  rw [map_smul, (ctx.st2.hω₁ (ctx.dual_pt_inf (ctx.pow_scPt_inf m))).1 a, ctx.pow_hω_sc m, ctx.pow_hω_sc (ρ₀_k a * m)]
  simp only [Discrete.natTrans_app]; rw [h_pre]
  apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl, h_fst0, mul_assoc]
private lemma pow_h_res_B :
    ({ toRingHom := IsLocalRing.residue ctx.B, commutes' := fun _ ↦ rfl } : ctx.B →ₐ[k] IsLocalRing.ResidueField ctx.B) =
      (Algebra.ofId k (IsLocalRing.ResidueField ctx.B)).comp ((TrivSqZeroExt.fstHom k k k).comp ctx.s_B) := by
  let z_B : ctx.B →ₐ[k] k := (TrivSqZeroExt.fstHom k k k).comp ctx.s_B; ext b_el
  have h_sub : b_el - algebraMap k ctx.B (z_B b_el) ∈ IsLocalRing.maximalIdeal ctx.B := by
    obtain ⟨d_el, hd⟩ := ctx.hτ_dvd (b_el - algebraMap k ctx.B (z_B b_el)) (by simp [z_B, TrivSqZeroExt.algebraMap_eq_inl])
    have h_pow0 : (b_el - algebraMap k ctx.B (z_B b_el)) ^ ctx.N = 0 := by rw [hd, mul_pow, ctx.hτ_pow, zero_mul]
    by_contra hnot; exact (IsLocalRing.notMem_maximalIdeal.mp hnot |>.pow ctx.N).ne_zero h_pow0
  have h_res0 : IsLocalRing.residue ctx.B (b_el - algebraMap k ctx.B (z_B b_el)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h_sub
  rw [map_sub, sub_eq_zero] at h_res0
  exact h_res0.trans (AlgHom.commutes (Algebra.ofId k (IsLocalRing.ResidueField ctx.B)) (z_B b_el)).symm
private lemma pow_h_coeff (l : Fin 2 → k) (i : ℕ) (g : ctx.B) (h_fac : ctx.fu l = ctx.τ_B ^ i * g)
    (γ : Module.Dual k ctx.B) (hγ : ∀ b_el : ctx.B, γ (ctx.τ_B ^ i * b_el) = (ctx.s_B b_el).fst)
    (y : carayolT₁Submodule X wE U k x₀_k ctx.B) (a : k)
    (hy : (⟨New.specOver.map ctx.s_B ≫ y.1, carayolT₁Submodule_precomp ctx.s_B y⟩ :
      carayolT₁Submodule X wE U k x₀_k (DualNumber k)) = ctx.pow_L_tan a) : γ (ctx.f ctx.B y l) = a ^ i * (ctx.s_B g).fst := by
  let resAlg (R : Type) [CommRing R] [Algebra k R] [IsLocalRing R] : R →ₐ[k] IsLocalRing.ResidueField R :=
    { toRingHom := IsLocalRing.residue R, commutes' := fun _ ↦ rfl }
  let z_B : ctx.B →ₐ[k] k := (TrivSqZeroExt.fstHom k k k).comp ctx.s_B
  have hy' : ctx.s_B.comp ((ctx.h_e_S1 ctx.B).symm y) = (TrivSqZeroExt.map (a • LinearMap.id)).comp ctx.y_L_alg := by
    apply (ctx.h_e_S1 (DualNumber k)).injective; apply Subtype.ext
    rw [ctx.e_S1_nat ctx.s_B ((ctx.h_e_S1 ctx.B).symm y), (ctx.h_e_S1 ctx.B).apply_symm_apply y]; exact congrArg Subtype.val hy
  have hy_red : z_B.comp ((ctx.h_e_S1 ctx.B).symm y) = ctx.o₀ := by
    change ((TrivSqZeroExt.fstHom k k k).comp ctx.s_B).comp ((ctx.h_e_S1 ctx.B).symm y) = ctx.o₀
    rw [AlgHom.comp_assoc, hy', ← AlgHom.comp_assoc]; ext x
    exact (by simp : (TrivSqZeroExt.map (a • LinearMap.id) (ctx.y_L_alg x)).fst = (ctx.y_L_alg x).fst).trans (AlgHom.congr_fun ctx.hy_L_fst x)
  obtain ⟨ψ, hψ_eq, -⟩ := ctx.e_lift ((ctx.h_e_S1 ctx.B).symm y) (by
    ext x; exact AlgHom.congr_fun (by dsimp only [resAlg]; rw [ctx.pow_h_res_B, AlgHom.comp_assoc, hy_red] :
      (resAlg ctx.B).comp ((ctx.h_e_S1 ctx.B).symm y) = (Algebra.ofId k _).comp ctx.o₀) x)
  have h_s_comp : ctx.s_B.comp ψ = (TrivSqZeroExt.map (a • LinearMap.id)).comp ctx.s_B := by
    have h_res_t : (resAlg (TrivSqZeroExt k k)).comp ((ctx.s_B.comp ψ).comp ctx.q_B) = (Algebra.ofId k _).comp ctx.o₀ := by
      rw [AlgHom.comp_assoc, hψ_eq, hy', ← AlgHom.comp_assoc]; ext x
      have h_m : (ctx.y_L_alg x).fst = ctx.o₀ x := AlgHom.congr_fun ctx.hy_L_fst x
      change IsLocalRing.residue (TrivSqZeroExt k k) (TrivSqZeroExt.map (a • LinearMap.id) (ctx.y_L_alg x)) = algebraMap k _ (ctx.o₀ x)
      have h_sub_triv : TrivSqZeroExt.map (a • LinearMap.id) (ctx.y_L_alg x) -
          algebraMap k (TrivSqZeroExt k k) (ctx.o₀ x) = TrivSqZeroExt.inr (a * (ctx.y_L_alg x).snd) := by
        ext <;> simp [h_m, TrivSqZeroExt.algebraMap_eq_inl]
      have h_mem_m : TrivSqZeroExt.map (a • LinearMap.id) (ctx.y_L_alg x) -
          algebraMap k (TrivSqZeroExt k k) (ctx.o₀ x) ∈ IsLocalRing.maximalIdeal (TrivSqZeroExt k k) := by
        rw [h_sub_triv]; by_contra hnot; exact (IsLocalRing.notMem_maximalIdeal.mp hnot |>.pow 2).ne_zero (by ext <;> simp)
      have h_res0 : IsLocalRing.residue (TrivSqZeroExt k k)
          (TrivSqZeroExt.map (a • LinearMap.id) (ctx.y_L_alg x) - algebraMap k (TrivSqZeroExt k k) (ctx.o₀ x)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr h_mem_m
      rw [map_sub, sub_eq_zero] at h_res0; exact h_res0.trans (AlgHom.commutes (Algebra.ofId k _) (ctx.o₀ x))
    obtain ⟨ψ', _, hψ'⟩ := ctx.e_lift ((ctx.s_B.comp ψ).comp ctx.q_B) (by ext x; exact AlgHom.congr_fun h_res_t x)
    exact (hψ' (ctx.s_B.comp ψ) rfl).trans (hψ' _ (by
      calc ((TrivSqZeroExt.map (a • LinearMap.id)).comp ctx.s_B).comp ctx.q_B
          = (TrivSqZeroExt.map (a • LinearMap.id)).comp (ctx.s_B.comp ctx.q_B) := AlgHom.comp_assoc _ _ _
        _ = ctx.s_B.comp ((ctx.h_e_S1 ctx.B).symm y) := by rw [ctx.hs_comp]; exact hy'.symm
        _ = ctx.s_B.comp (ψ.comp ctx.q_B) := by rw [hψ_eq])).symm
  have hψ_apply (b_el : ctx.B) : ctx.s_B (ψ b_el) = TrivSqZeroExt.map (a • LinearMap.id) (ctx.s_B b_el) := AlgHom.congr_fun h_s_comp b_el
  obtain ⟨b_step, hb_step⟩ : ctx.τ_B ∣ ψ ctx.τ_B := ctx.hτ_dvd (ψ ctx.τ_B) (by simp [hψ_apply, ctx.hτ_fst])
  have hb_fst : (ctx.s_B b_step).fst = a := by
    simpa [hb_step, ctx.hτ_fst, ctx.hτ_snd, mul_comm] using congrArg TrivSqZeroExt.snd (hψ_apply ctx.τ_B)
  have hy_eq : y = ⟨New.specOver.map ψ ≫ ctx.y_B.1, carayolT₁Submodule_precomp ψ ctx.y_B⟩ := by
    apply Subtype.ext; have h_s := ctx.e_S1_nat ψ ctx.q_B; rw [hψ_eq, (ctx.h_e_S1 ctx.B).apply_symm_apply y] at h_s; exact h_s
  have hf_eq : ctx.f ctx.B y l = ψ (ctx.fu l) := by rw [hy_eq]; exact ctx.h_f_nat ψ ctx.y_B l
  rw [hf_eq, h_fac, map_mul, map_pow, hb_step, mul_pow, mul_assoc, hγ, map_mul, map_pow,
    hψ_apply, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, hb_fst]; simp
/-- **Power-of-`q` divisibility (`hfu_pow`)**: if `fu l = τ_B ^ i * g` with `τ_B ^ i ≠ 0` and
`(s_B g).fst ≠ 0`, then `i` is a power of `|𝓞 E / ker ρ₀_k|`. -/
theorem hfu_pow (l : Fin 2 → k) (i : ℕ) (g : ctx.B) (h_fac : ctx.fu l = ctx.τ_B ^ i * g)
    (hi_ne : ctx.τ_B ^ i ≠ 0) (hg_ne : (ctx.s_B g).fst ≠ 0) :
    i ∈ Submonoid.powers (Nat.card (𝓞 (cmCompositum F d) ⧸ RingHom.ker ρ₀_k)) := by
  let E := cmCompositum F d; let z_B : ctx.B →ₐ[k] k := (TrivSqZeroExt.fstHom k k k).comp ctx.s_B
  obtain ⟨h_top, h_scale⟩ := New.Variety.adjoin_eq_top_and_exists_algHom_eq_smul z_B ctx.hτ_pow ctx.hτ_dvd
  let V_i1 : Submodule k ctx.B := (Ideal.span {ctx.τ_B ^ (i + 1)} : Ideal ctx.B).restrictScalars k
  have hτ_not_mem : ctx.τ_B ^ i ∉ V_i1 := by
    intro hmem; obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hmem
    have h_eq : (1 - x * ctx.τ_B) * ctx.τ_B ^ i = 0 := by
      calc (1 - x * ctx.τ_B) * ctx.τ_B ^ i = ctx.τ_B ^ i - x * (ctx.τ_B * ctx.τ_B ^ i) := by ring
        _ = ctx.τ_B ^ i - x * ctx.τ_B ^ (i + 1) := by rw [pow_succ']
        _ = ctx.τ_B ^ i - ctx.τ_B ^ (i + 1) * x := by rw [mul_comm x]
        _ = 0 := sub_eq_zero.mpr hx
    have hx_unit : IsUnit (1 - x * ctx.τ_B) := by
      have hτ_m : ctx.τ_B ∈ IsLocalRing.maximalIdeal ctx.B := by
        by_contra hnot; exact ((IsLocalRing.notMem_maximalIdeal.mp hnot).pow ctx.N).ne_zero ctx.hτ_pow
      have hmul_m : x * ctx.τ_B ∈ IsLocalRing.maximalIdeal ctx.B := (IsLocalRing.maximalIdeal ctx.B).mul_mem_left x hτ_m
      exact IsLocalRing.notMem_maximalIdeal.mp fun h_mem ↦ (IsLocalRing.maximalIdeal.isMaximal ctx.B).ne_top
        ((Ideal.eq_top_iff_one _).mpr <| by simpa using (IsLocalRing.maximalIdeal ctx.B).add_mem h_mem hmul_m)
    exact hi_ne (hx_unit.mul_right_eq_zero.mp h_eq)
  have : Module.Finite k ctx.B := ctx.finite_B; let bV := Module.finBasis k (ctx.B ⧸ V_i1)
  have hq_ne : V_i1.mkQ (ctx.τ_B ^ i) ≠ 0 := by rw [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]; exact hτ_not_mem
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, bV.repr (V_i1.mkQ (ctx.τ_B ^ i)) j₀ ≠ 0 := by
    by_contra h_all; push Not at h_all; apply hq_ne; rw [← bV.sum_repr (V_i1.mkQ (ctx.τ_B ^ i))]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [h_all j, zero_smul]
  let γ : Module.Dual k ctx.B := ((bV.repr (V_i1.mkQ (ctx.τ_B ^ i)) j₀)⁻¹ • bV.coord j₀).comp V_i1.mkQ
  have hγ : ∀ b_el : ctx.B, γ (ctx.τ_B ^ i * b_el) = (ctx.s_B b_el).fst := fun b_el ↦ by
    obtain ⟨d_el, hd⟩ := ctx.hτ_dvd (b_el - (ctx.s_B b_el).fst • 1) (by simp)
    have h_mul : ctx.τ_B ^ i * b_el = (ctx.s_B b_el).fst • ctx.τ_B ^ i + ctx.τ_B ^ (i + 1) * d_el := by
      nth_rw 1 [eq_add_of_sub_eq hd]; rw [mul_add, Algebra.mul_smul_comm, mul_one, ← mul_assoc, ← pow_succ, add_comm]
    have hd_0 : V_i1.mkQ (ctx.τ_B ^ (i + 1) * d_el) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact Ideal.mem_span_singleton.mpr ⟨d_el, rfl⟩
    simp only [γ, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, h_mul, map_add, map_smul, hd_0, map_zero, add_zero]
    rw [show bV.coord j₀ (V_i1.mkQ (ctx.τ_B ^ i)) = bV.repr (V_i1.mkQ (ctx.τ_B ^ i)) j₀ from rfl, inv_mul_cancel₀ hj₀, mul_one]
  have h_lift_a (a : k) : ∃ y : carayolT₁Submodule X wE U k x₀_k ctx.B,
      (⟨New.specOver.map ctx.s_B ≫ y.1, carayolT₁Submodule_precomp ctx.s_B y⟩ :
        carayolT₁Submodule X wE U k x₀_k (DualNumber k)) = ctx.pow_L_tan a := by
    obtain ⟨σ, hσ⟩ := h_scale a
    have h_eq : ctx.s_B.comp σ = (TrivSqZeroExt.map (a • LinearMap.id)).comp ctx.s_B :=
      AlgHom.ext_of_adjoin_eq_top h_top (by rintro b_el rfl; apply TrivSqZeroExt.ext <;> simp [hσ, ctx.hτ_fst])
    refine ⟨ctx.h_e_S1 ctx.B (σ.comp ctx.q_B), Subtype.ext ?_⟩
    change New.specOver.map ctx.s_B ≫ (ctx.h_e_S1 ctx.B (σ.comp ctx.q_B)).1 = (ctx.pow_L_tan a).1
    rw [← ctx.e_S1_nat ctx.s_B (σ.comp ctx.q_B), ← AlgHom.comp_assoc, h_eq, AlgHom.comp_assoc, ctx.hs_comp]; rfl
  choose pt h_pt using h_lift_a
  let F_res := 𝓞 E ⧸ RingHom.ker ρ₀_k
  have : (RingHom.ker ρ₀_k).IsMaximal := (RingHom.ker_isPrime ρ₀_k).isMaximal (by rw [ctx.hker_ρk]; exact wE.ne_bot)
  let : Field F_res := Ideal.Quotient.field (RingHom.ker ρ₀_k); algebraize [ρ₀_k.kerLift]
  have : Finite F_res := Ideal.finiteQuotientOfFreeOfNeBot (RingHom.ker ρ₀_k) (by rw [ctx.hker_ρk]; exact wE.ne_bot)
  have h_pow_eq_div (y : carayolT₁Submodule X wE U k x₀_k ctx.B) (a : k)
      (hy : (⟨New.specOver.map ctx.s_B ≫ y.1, carayolT₁Submodule_precomp ctx.s_B y⟩ :
        carayolT₁Submodule X wE U k x₀_k (DualNumber k)) = ctx.pow_L_tan a) :
      a ^ i = γ (ctx.f ctx.B y l) / (ctx.s_B g).fst := eq_div_of_mul_eq hg_ne (ctx.pow_h_coeff l i g h_fac γ hγ y a hy).symm
  have h_lin : IsLinearMap F_res fun a : k ↦ a ^ i := by
    refine ⟨fun a₁ a₂ ↦ ?_, Quot.ind fun a₁ a₂ ↦ ?_⟩
    · let y_sum := pt a₁ + pt a₂
      have hy_sum : (⟨New.specOver.map ctx.s_B ≫ y_sum.1, carayolT₁Submodule_precomp ctx.s_B y_sum⟩ :
          carayolT₁Submodule X wE U k x₀_k (DualNumber k)) = ctx.pow_L_tan (a₁ + a₂) := Subtype.ext <| by
        change New.specOver.map ctx.s_B ≫ ((pt a₁).1 + (pt a₂).1) = (ctx.pow_L_tan (a₁ + a₂)).1
        rw [map_add, AddMonObj.comp_add]; exact congrArg₂ (· + ·) (congrArg Subtype.val (h_pt a₁)) (congrArg Subtype.val (h_pt a₂))
      have hf_sum : ctx.f ctx.B y_sum l = ctx.f ctx.B (pt a₁) l + ctx.f ctx.B (pt a₂) l :=
        congrArg (fun fn : (Fin 2 → k) →ₗ[k] ctx.B ↦ fn l) ((ctx.f ctx.B).map_add (pt a₁) (pt a₂))
      rw [h_pow_eq_div y_sum (a₁ + a₂) hy_sum, hf_sum, map_add, add_div, ← h_pow_eq_div _ a₁ (h_pt a₁), ← h_pow_eq_div _ a₂ (h_pt a₂)]
    · let y_smul := a₁ • pt a₂
      have hy_smul : (⟨New.specOver.map ctx.s_B ≫ y_smul.1, carayolT₁Submodule_precomp ctx.s_B y_smul⟩ :
          carayolT₁Submodule X wE U k x₀_k (DualNumber k)) = ctx.pow_L_tan (ρ₀_k a₁ * a₂) := Subtype.ext <| by
        change New.specOver.map ctx.s_B ≫ (a₁ • (pt a₂).1) = (ctx.pow_L_tan (ρ₀_k a₁ * a₂)).1
        rw [← ctx.pow_L_tan_smul a₁ a₂, New.ModuleObj.comp_smul]; exact congrArg (a₁ • ·) (congrArg Subtype.val (h_pt a₂))
      have hf_smul : ctx.f ctx.B y_smul l = ρ₀_k a₁ • ctx.f ctx.B (pt a₂) l :=
        congrArg (fun fn : (Fin 2 → k) →ₗ[k] ctx.B ↦ fn l) (ctx.h_f_smul a₁ (pt a₂))
      change (ρ₀_k a₁ * a₂) ^ i = ρ₀_k a₁ * a₂ ^ i
      rw [h_pow_eq_div y_smul (ρ₀_k a₁ * a₂) hy_smul, hf_smul, map_smul, smul_eq_mul, mul_div_assoc, ← h_pow_eq_div _ a₂ (h_pt a₂)]
  exact New.Variety.mem_powers_card_of_isLinearMap_pow F_res h_lin
end
end CarayolStep5Ctx
alias carayol_step5_hfu_pow := CarayolStep5Ctx.hfu_pow
end Lib.HilbertGalois.Carayol
