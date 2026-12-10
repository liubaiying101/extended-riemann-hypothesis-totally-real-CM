module
public import Lib.HilbertGalois.Carayol.CarayolTangentDeformMap
import Lib.HilbertGalois.Carayol.CarayolDrinfeldRigidity
import Lib.HilbertGalois.Carayol.CarayolMoritaDeformation
import Lib.HilbertGalois.Carayol.CarayolTangentDrinfeldAux
import Lib.HilbertGalois.Carayol.CarayolTangentPowBound
import Lib.HilbertGalois.Carayol.CarayolTangentRankOne
import Lib.HilbertGalois.Carayol.CarayolTangentSepAux
import Lib.Shimura.AbelianScheme.IsogenyFlatness
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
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

private lemma hsep_all (l : Fin 2 → k) (hl_f₀ : ∀ y : carayolT₁Submodule X wE U k x₀_k k, ctx.f₀ y l = 0)
    (hl_fu : ctx.fu l = 0) (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] [Module.Finite k C]
    (y : carayolT₁Submodule X wE U k x₀_k C) : ctx.f C y l = 0 := by
  let resC : C →ₐ[k] IsLocalRing.ResidueField C := ⟨IsLocalRing.residue C, fun _ ↦ rfl⟩
  have : Module.Finite k (IsLocalRing.ResidueField C) :=
    Module.Finite.of_surjective resC.toLinearMap IsLocalRing.residue_surjective
  let e_res : IsLocalRing.ResidueField C ≃ₐ[k] k := AlgEquiv.symm <|
    AlgEquiv.ofBijective (Algebra.ofId k (IsLocalRing.ResidueField C)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let π_C : C →ₐ[k] k := e_res.toAlgHom.comp resC
  let y_red : carayolT₁Submodule X wE U k x₀_k k := ctx.h_e_S1 k (π_C.comp ((ctx.h_e_S1 C).symm y))
  let y_const : carayolT₁Submodule X wE U k x₀_k C := ctx.h_e_S1 C ((Algebra.ofId k C).comp ((ctx.h_e_S1 k).symm y_red))
  have hy_const_val : ctx.f C y_const l = 0 := by
    have hy_c : y_const = ⟨New.specOver.map (Algebra.ofId k C) ≫ y_red.1, carayolT₁Submodule_precomp _ y_red⟩ :=
      Subtype.ext ((ctx.e_S1_nat (Algebra.ofId k C) ((ctx.h_e_S1 k).symm y_red)).trans (by rw [(ctx.h_e_S1 k).apply_symm_apply]))
    rw [hy_c, ctx.h_f_nat (Algebra.ofId k C) y_red l, show ctx.f k y_red l = ctx.f₀ y_red l from rfl, hl_f₀ y_red, map_zero]
  let y_diff : carayolT₁Submodule X wE U k x₀_k C := y - y_const
  have h_res_diff : resC.comp ((ctx.h_e_S1 C).symm y_diff) = (Algebra.ofId k _).comp ctx.o₀ := by
    have h_pi_diff : π_C.comp ((ctx.h_e_S1 C).symm y_diff) = ctx.o₀ := by
      apply (ctx.h_e_S1 k).injective; apply Subtype.ext
      rw [ctx.e_S1_nat π_C ((ctx.h_e_S1 C).symm y_diff), (ctx.h_e_S1 C).apply_symm_apply]
      have h_yconst_red : New.specOver.map π_C ≫ y_const.1 = y_red.1 := by
        rw [← ctx.e_S1_nat π_C ((Algebra.ofId k C).comp ((ctx.h_e_S1 k).symm y_red))]
        have h_id : π_C.comp (Algebra.ofId k C) = AlgHom.id k k := by ext
        rw [← AlgHom.comp_assoc, h_id, AlgHom.id_comp, (ctx.h_e_S1 k).apply_symm_apply]
      have h_y_red : New.specOver.map π_C ≫ y.1 = y_red.1 := by
        have h_e := ctx.e_S1_nat π_C ((ctx.h_e_S1 C).symm y)
        rw [(ctx.h_e_S1 C).apply_symm_apply] at h_e; exact h_e.symm
      change New.specOver.map π_C ≫ (y.1 - y_const.1) = (ctx.h_e_S1 k ctx.o₀).1
      rw [AddGrpObj.comp_sub, h_y_red, h_yconst_red, sub_self, ctx.ho₀]
    have h_comp : resC = (Algebra.ofId k (IsLocalRing.ResidueField C)).comp π_C := by
      ext x; change IsLocalRing.residue C x = algebraMap k _ (e_res (IsLocalRing.residue C x))
      rw [← e_res.symm_apply_apply (IsLocalRing.residue C x), AlgEquiv.apply_symm_apply]
      exact (AlgHom.commutes e_res.symm.toAlgHom _).symm
    rw [h_comp, AlgHom.comp_assoc, h_pi_diff]
  obtain ⟨ψ_B, hψ_B, -⟩ := ctx.e_lift ((ctx.h_e_S1 C).symm y_diff) (congrArg AlgHom.toRingHom h_res_diff)
  have hy_diff_val : ctx.f C y_diff l = 0 := by
    have hy_d : y_diff = ⟨New.specOver.map ψ_B ≫ ctx.y_B.1, carayolT₁Submodule_precomp ψ_B ctx.y_B⟩ := by
      apply Subtype.ext; have h1 := ctx.e_S1_nat ψ_B ctx.q_B
      rw [hψ_B, (ctx.h_e_S1 C).apply_symm_apply y_diff] at h1; exact h1
    rw [hy_d, ctx.h_f_nat ψ_B ctx.y_B l, show ctx.f ctx.B ctx.y_B l = ctx.fu l from rfl, hl_fu, map_zero]
  have hy_split : ctx.f C y l = ctx.f C y_diff l + ctx.f C y_const l := by
    have h_add := congrArg (fun fn : (Fin 2 → k) →ₗ[k] C ↦ fn l) ((ctx.f C).map_add y_diff y_const)
    change ctx.f C (y_diff + y_const) l = _ at h_add; rwa [sub_add_cancel] at h_add
  rw [hy_split, hy_diff_val, hy_const_val, add_zero]

omit [IsAlgClosed k] [Fact (ringChar k).Prime] in
private lemma sep_hz_to_τ_gbc (l : Fin 2 → k) :
    New.IsGroupBaseChange (sep_m_l l)
      (τ_k.pullbackMap (f := sep_m_l l) (x₀ := sep_z_l τ_k l) rfl) :=
  carayol_isGroupBaseChange_pullbackMap rfl

omit [IsAlgClosed k] [Fact (ringChar k).Prime] in
private lemma hsep_pb_left {z : CarayolThetaObject X (Spec (CommRingCat.of (DualNumber k)))}
    (hz : New.Variety.sqZeroReduction k k ≫ z = x₀_k)
    {T : Over (Spec (CommRingCat.of (DualNumber k)))} {B' : CommRingCat}
    {b' : Spec B' ⟶ Spec (CommRingCat.of k)}
    (t : (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b') ⟶ T)
    (y : T ⟶ z.groupScheme) :
    (x₀_k.isGroupBaseChange.pointEquiv
      ((carayol_isGroupBaseChange_pullbackMap hz).pointEquiv.symm (t ≫ y))).left =
      (t ≫ y).left ≫ z.toFamily.left := by
  have h1 := congrArg Over.Hom.left
    ((carayol_isGroupBaseChange_pullbackMap hz).pointEquiv.apply_symm_apply (t ≫ y))
  have hp : (z.pullbackMap hz).left ≫ z.toFamily.left = x₀_k.toFamily.left :=
    z.isGroupBaseChange.isPullback.lift_fst _ _ _
  rw [New.IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left] at h1
  rw [New.IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left, ← hp,
    ← Category.assoc, h1]

include ctx in
private lemma hsep_ker (l : Fin 2 → k)
    (hl_all : ∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] [Module.Finite k C]
      (y : carayolT₁Submodule X wE U k x₀_k C), ctx.f C y l = 0)
    (G : (sep_z₀ x₀_k).groupScheme ⟶ (sep_z_l τ_k l).groupScheme)
    (hG_agree : ∀ (T : Over (Spec (CommRingCat.of (DualNumber k))))
      (y' : T ⟶ (sep_z_l τ_k l).groupScheme) (y : T ⟶ (sep_z₀ x₀_k).groupScheme),
      (∀ (B : CommRingCat) (b : Spec B ⟶ Spec (CommRingCat.of k))
        (t : (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b) ⟶ T),
        (carayol_isGroupBaseChange_pullbackMap (ctx.sep_hqz l)).pointEquiv.symm (t ≫ y') =
          (carayol_isGroupBaseChange_pullbackMap (sep_hq₀ (x₀_k := x₀_k))).pointEquiv.symm (t ≫ y)) →
      y ≫ G = ((star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) * ctx.c) • y')
    (C : Type) [CommRing C] [IsLocalRing C] [Algebra (DualNumber k) C]
    [Module.Finite (DualNumber k) C] [IsNoetherianRing C]
    (y : New.specOver (DualNumber k) C ⟶ (sep_z₀ x₀_k).groupScheme)
    (hy : y ≫ (ctx.c • 𝟙 (sep_z₀ x₀_k).groupScheme) = 0) : y ≫ G = 0 := by
  let m_l := sep_m_l l; let z_l := sep_z_l τ_k l; let z₀ := sep_z₀ x₀_k
  let z_to_τ := τ_k.pullbackMap (f := m_l) (x₀ := z_l) rfl
  have hz_to_τ_gbc := sep_hz_to_τ_gbc (τ_k := τ_k) l
  let βstar := star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))
  algebraize [(algebraMap (DualNumber k) C).comp (TrivSqZeroExt.inlHom k k)]
  have : Module.Finite k C := Module.Finite.trans (DualNumber k) C
  let θ := (TrivSqZeroExt.liftEquivOfComm (A := C)
    ⟨(DualNumber.eps : DualNumber k) • LinearMap.applyₗ' (R := k) C l, by
      intro a b; simp only [LinearMap.smul_apply]
      rw [smul_mul_smul_comm, DualNumber.eps_mul_eps, zero_smul]⟩).toRingHom
  have hθ_def (z : TrivSqZeroExt C ((Fin 2 → k) →ₗ[k] C)) :
      θ z = z.fst + (DualNumber.eps : DualNumber k) • z.snd l := by
    change (TrivSqZeroExt.liftEquivOfComm _) z = _
    rw [TrivSqZeroExt.liftEquivOfComm_apply, TrivSqZeroExt.lift_def]; rfl
  let d_C : Over.mk ((New.specOver (DualNumber k) C).hom ≫ m_l) ⟶
      Over.mk (New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C))) :=
    Over.homMk (New.specMap θ) (by
      dsimp only [Over.mk_hom, m_l, sep_m_l, New.specOver, New.specMap]
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2; ext a
      dsimp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe,
        Function.comp_apply, New.Variety.TangentBound.sqZeroMap]
      change θ (TrivSqZeroExt.inl (algebraMap k C a.fst) +
          TrivSqZeroExt.inr ((Algebra.ofId k C).toLinearMap ∘ₗ a.snd)) =
        algebraMap (DualNumber k) C (TrivSqZeroExt.map (Module.Dual.eval k (Fin 2 → k) l) a)
      rw [hθ_def, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.ofId_apply]
      have ha : TrivSqZeroExt.map (Module.Dual.eval k (Fin 2 → k) l) a =
          TrivSqZeroExt.inl a.fst + TrivSqZeroExt.inl (a.snd l) * (DualNumber.eps : DualNumber k) := by
        rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq (TrivSqZeroExt.map _ a),
          TrivSqZeroExt.fst_map, TrivSqZeroExt.snd_map, DualNumber.eps, TrivSqZeroExt.inl_mul_inr,
          smul_eq_mul, mul_one]; rfl
      rw [ha, map_add, map_mul]
      change algebraMap k C a.fst + (DualNumber.eps : DualNumber k) • algebraMap k C (a.snd l) =
        algebraMap (DualNumber k) C (algebraMap k (DualNumber k) a.fst) +
          algebraMap (DualNumber k) C (algebraMap k (DualNumber k) (a.snd l)) *
            algebraMap (DualNumber k) C DualNumber.eps
      rw [← IsScalarTower.algebraMap_apply k (DualNumber k) C,
        ← IsScalarTower.algebraMap_apply k (DualNumber k) C, Algebra.smul_def, mul_comm])
  have hz₀_gbc := carayol_isGroupBaseChange_pullbackMap
    (X := X) (x := x₀_k) (x₀ := z₀) (f := New.specMap (algebraMap k (DualNumber k))) rfl
  let v_k : New.specOver k C ⟶ x₀_k.groupScheme :=
    Over.homMk (U := New.specOver k C) (V := (Over.map (New.specMap (algebraMap k (DualNumber k)))).obj
      (New.specOver (DualNumber k) C)) (𝟙 _)
      (by dsimp [New.specOver, New.specMap]; rw [Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]) ≫
      hz₀_gbc.pointEquiv y
  have hv_k : ctx.c • v_k = 0 := by
    have hy_c : ctx.c • y = 0 := by rwa [New.ModuleObj.comp_smul, Category.comp_id] at hy
    rw [← New.ModuleObj.comp_smul, ← map_smul, hy_c, map_zero, AddMonObj.comp_zero]
  let Y_v_τ : Over.mk ((New.specOver (DualNumber k) C).hom ≫ m_l) ⟶ τ_k.groupScheme := d_C ≫ ctx.Y v_k
  let y' : New.specOver (DualNumber k) C ⟶ z_l.groupScheme :=
    hz_to_τ_gbc.pointEquiv.symm (Over.homMk (𝟙 _) (Category.id_comp _) ≫ Y_v_τ)
  obtain ⟨_, ψ_red, _, -, hψ_isSq, hψ_ker, hψ_univ⟩ := New.Variety.exists_isReductionModEps (New.specOver (DualNumber k) C).hom
  have hθ_red : CommRingCat.ofHom θ ≫ ψ_red =
      CommRingCat.ofHom (TrivSqZeroExt.fstHom C C ((Fin 2 → k) →ₗ[k] C)).toRingHom ≫ ψ_red := by
    ext a; change ψ_red (θ a) = ψ_red (TrivSqZeroExt.fst a)
    have h_eps0 : ψ_red (algebraMap (DualNumber k) C DualNumber.eps) = 0 :=
      (hψ_ker _).mpr ⟨1, by
        change algebraMap (DualNumber k) C DualNumber.eps =
          Spec.preimage (New.specMap (algebraMap (DualNumber k) C)) DualNumber.eps * 1
        rw [New.specMap, Spec.preimage_map, mul_one]; rfl⟩
    rw [hθ_def, map_add, Algebra.smul_def, map_mul, h_eps0, zero_mul, add_zero]
  have h_agree : ∀ (B' : CommRingCat) (b' : Spec B' ⟶ Spec (CommRingCat.of k))
      (t : (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b') ⟶
        New.specOver (DualNumber k) C),
      (carayol_isGroupBaseChange_pullbackMap (ctx.sep_hqz l)).pointEquiv.symm (t ≫ y') =
        (carayol_isGroupBaseChange_pullbackMap (sep_hq₀ (x₀_k := x₀_k))).pointEquiv.symm (t ≫ y) := by
    intro B' b' t; obtain ⟨s', hs'⟩ := hψ_univ t.w
    apply x₀_k.isGroupBaseChange.pointEquiv.injective; apply Over.OverMorphism.ext
    refine (hsep_pb_left (ctx.sep_hqz l) t y').trans
      (Eq.trans ?_ (hsep_pb_left (sep_hq₀ (x₀_k := x₀_k)) t y).symm)
    change (t.left ≫ y'.left) ≫ z_l.toFamily.left = (t.left ≫ y.left) ≫ z₀.toFamily.left
    have hy'_tot : y'.left ≫ z_l.toFamily.left =
        New.specMap θ ≫ (ctx.Y v_k).left ≫ τ_k.toFamily.left := by
      have h1 := congrArg Over.Hom.left
        (hz_to_τ_gbc.pointEquiv.apply_symm_apply (Over.homMk (𝟙 _) (Category.id_comp _) ≫ Y_v_τ))
      have hp : z_to_τ.left ≫ τ_k.toFamily.left = z_l.toFamily.left :=
        τ_k.isGroupBaseChange.isPullback.lift_fst _ _ _
      rw [New.IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left] at h1
      have h1' : y'.left ≫ z_to_τ.left = New.specMap θ ≫ (ctx.Y v_k).left := by
        calc y'.left ≫ z_to_τ.left
          _ = (Over.homMk (𝟙 _) (Category.id_comp _) ≫ Y_v_τ).left := h1
          _ = New.specMap θ ≫ (ctx.Y v_k).left := by
            rw [Over.comp_left]; change 𝟙 _ ≫ (d_C ≫ ctx.Y v_k).left = _
            rw [Category.id_comp, Over.comp_left]; rfl
      rw [← hp, ← Category.assoc, h1', Category.assoc]
    have h_red_Y : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom C C ((Fin 2 → k) →ₗ[k] C)).toRingHom) ≫
        (ctx.Y v_k).left ≫ τ_k.toFamily.left = v_k.left ≫ x₀_k.toFamily.left := by
      have h1 := congrArg Over.Hom.left (ctx.hY v_k)
      have hp : (τ_k.pullbackMap ctx.hred_k).left ≫ τ_k.toFamily.left = x₀_k.toFamily.left :=
        τ_k.isGroupBaseChange.isPullback.lift_fst _ _ _
      rw [New.IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.comp_left, Over.map_map_left] at h1
      have h1' : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom C C ((Fin 2 → k) →ₗ[k] C)).toRingHom) ≫
          (ctx.Y v_k).left = v_k.left ≫ (τ_k.pullbackMap ctx.hred_k).left := h1
      rw [← hp, ← Category.assoc]; exact (congrArg (· ≫ τ_k.toFamily.left) h1').trans (Category.assoc _ _ _)
    have hy_tot : y.left ≫ z₀.toFamily.left = v_k.left ≫ x₀_k.toFamily.left := by
      have hp : (x₀_k.pullbackMap (f := New.specMap (algebraMap k (DualNumber k))) (x₀ := z₀) rfl).left ≫
          x₀_k.toFamily.left = z₀.toFamily.left := x₀_k.isGroupBaseChange.isPullback.lift_fst _ _ _
      have hv_eq : v_k.left = y.left ≫
          (x₀_k.pullbackMap (f := New.specMap (algebraMap k (DualNumber k))) (x₀ := z₀) rfl).left :=
        calc v_k.left
          _ = 𝟙 _ ≫ (hz₀_gbc.pointEquiv y).left := rfl
          _ = y.left ≫ (x₀_k.pullbackMap (f := New.specMap (algebraMap k (DualNumber k)))
                (x₀ := z₀) rfl).left := by
            rw [Category.id_comp, New.IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left]
      rw [← hp, ← Category.assoc, ← hv_eq]
    have h_spec_red : Spec.map ψ_red ≫ New.specMap θ =
        Spec.map ψ_red ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom C C ((Fin 2 → k) →ₗ[k] C)).toRingHom) := by
      rw [New.specMap, ← Spec.map_comp, ← Spec.map_comp, hθ_red, Spec.map_comp]
    calc (t.left ≫ y'.left) ≫ z_l.toFamily.left
      _ = t.left ≫ New.specMap θ ≫ (ctx.Y v_k).left ≫ τ_k.toFamily.left := by rw [Category.assoc, hy'_tot]
      _ = s' ≫ (Spec.map ψ_red ≫ New.specMap θ) ≫ (ctx.Y v_k).left ≫ τ_k.toFamily.left := by
        rw [← hs']; simp only [Category.assoc]
      _ = s' ≫ Spec.map ψ_red ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom C C ((Fin 2 → k) →ₗ[k] C)).toRingHom) ≫
          (ctx.Y v_k).left ≫ τ_k.toFamily.left := by rw [h_spec_red]; simp only [Category.assoc]
      _ = s' ≫ Spec.map ψ_red ≫ v_k.left ≫ x₀_k.toFamily.left := by rw [h_red_Y]
      _ = (s' ≫ Spec.map ψ_red) ≫ y.left ≫ z₀.toFamily.left := by rw [← hy_tot, ← Category.assoc]
      _ = (t.left ≫ y.left) ≫ z₀.toFamily.left := by rw [hs', Category.assoc]
  refine (hG_agree _ y' y h_agree).trans ?_
  rw [mul_smul]
  obtain ⟨h_fst0, h_snd0, h_q12_fst0, h_q12_snd0⟩ := ctx.sep_omega_v_pair hv_k l hl_all
  let fst_sq := CommRingCat.ofHom (TrivSqZeroExt.fstHom C C ((Fin 2 → k) →ₗ[k] C)).toRingHom
  have h_isSq_sq : New.IsSqZeroExt fst_sq := New.isSqZeroExt_fstHom
  let hquat_τ := carayol_pullback_quatAct_laws X τ_k
  let quatAct_τ : 𝒪.carrier → (τ_k.groupScheme ⟶ τ_k.groupScheme) :=
    fun q ↦ (Over.pullback τ_k).map (X.quatAct q)
  have h_d_kill (Z_pt : Over.mk (New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C))) ⟶ τ_k.groupScheme)
      (hZ_inf : New.IsInfinitesimal fst_sq Z_pt)
      (hf0 : (ctx.st2.ω₁ Z_pt).fst = 0) (hs0 : (ctx.st2.ω₁ Z_pt).snd l = 0) : ctx.st2.ω₁ (d_C ≫ Z_pt) = 0 := by
    rw [(ctx.st2.hω₁ hZ_inf).2.2.2.2 d_C rfl]; change θ (ctx.st2.ω₁ Z_pt) = 0
    rw [hθ_def, hf0, hs0, smul_zero, add_zero]
  have hc_v_inf : New.IsInfinitesimal fst_sq (ctx.c • ctx.Y v_k) := by
    rw [New.IsInfinitesimal]
    let s := New.specMap (New.Variety.TangentBound.sqZeroMap (M := Fin 2 → k) (Algebra.ofId k C))
    let ι : Over.mk (Spec.map fst_sq ≫ (Over.mk s).hom) ⟶
        (Over.map (New.Variety.sqZeroReduction k (Module.Dual k (Fin 2 → k)))).obj (New.specOver k C) :=
      Over.homMk (𝟙 _) (by rw [Category.id_comp]; exact (New.Variety.TangentBound.toSqZeroSpec (k := k) (M := Fin 2 → k) C).w.symm)
    have h_fac : (Over.homMk (Spec.map fst_sq) rfl : Over.mk (Spec.map fst_sq ≫ (Over.mk s).hom) ⟶ Over.mk s) =
        ι ≫ New.Variety.TangentBound.toSqZeroSpec C := Over.OverMorphism.ext (by simp [ι]; rfl)
    have hz0 : New.Variety.TangentBound.toSqZeroSpec C ≫ (ctx.c • ctx.Y v_k) = 0 := by
      rw [New.ModuleObj.comp_smul, ctx.hY, ← map_smul, hv_k, map_zero]
    exact (congrArg (· ≫ (ctx.c • ctx.Y v_k)) h_fac).trans ((Category.assoc ι _ _).trans ((congrArg (ι ≫ ·) hz0).trans (AddMonObj.comp_zero ι)))
  have hc_v_q12_inf : New.IsInfinitesimal fst_sq ((ctx.c • ctx.Y v_k) ≫ quatAct_τ U.q₁₂) := by
    have _ := (hquat_τ.1 U.q₁₂).toIsAddMonHom
    rw [New.IsInfinitesimal, ← Category.assoc, hc_v_inf, AddMonObj.zero_comp]
  have hω_d1 : ctx.st2.ω₁ (d_C ≫ (ctx.c • ctx.Y v_k)) = 0 := h_d_kill (ctx.c • ctx.Y v_k) hc_v_inf h_fst0 h_snd0
  have hω_d2 : ctx.st2.ω₁ ((d_C ≫ (ctx.c • ctx.Y v_k)) ≫ quatAct_τ U.q₁₂) = 0 := by
    rw [Category.assoc]; exact h_d_kill ((ctx.c • ctx.Y v_k) ≫ quatAct_τ U.q₁₂) hc_v_q12_inf h_q12_fst0 h_q12_snd0
  have := hψ_isSq
  have h_d_inf' : New.IsInfinitesimal ψ_red (d_C ≫ (ctx.c • ctx.Y v_k)) := by
    rw [New.IsInfinitesimal]; apply Over.OverMorphism.ext
    have h_spec_red : Spec.map ψ_red ≫ d_C.left = Spec.map ψ_red ≫ Spec.map fst_sq := by
      change Spec.map ψ_red ≫ New.specMap θ = Spec.map ψ_red ≫ Spec.map fst_sq
      rw [New.specMap, ← Spec.map_comp, ← Spec.map_comp, hθ_red]
    have h_tri : Spec.map ψ_red ≫ Spec.map fst_sq ≫ (Over.mk (New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C)))).hom =
        Spec.map ψ_red ≫ ((New.specOver (DualNumber k) C).hom ≫ m_l) := by
      rw [← Category.assoc, ← h_spec_red, Category.assoc, d_C.w]; rfl
    let f_red : Over.mk (Spec.map ψ_red ≫ ((New.specOver (DualNumber k) C).hom ≫ m_l)) ⟶
        Over.mk (Spec.map fst_sq ≫ (Over.mk (New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C)))).hom) :=
      Over.homMk (Spec.map ψ_red) h_tri
    have h0_comp : f_red ≫ (0 : Over.mk (Spec.map fst_sq ≫ (Over.mk (New.specMap
        (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C)))).hom) ⟶ τ_k.groupScheme) = 0 := AddMonObj.comp_zero f_red
    have hc_v0 := congrArg Over.Hom.left hc_v_inf; rw [Over.comp_left] at hc_v0
    change Spec.map fst_sq ≫ (ctx.c • ctx.Y v_k).left = _ at hc_v0
    change Spec.map ψ_red ≫ (d_C.left ≫ (ctx.c • ctx.Y v_k).left) = _
    rw [← Category.assoc, h_spec_red, Category.assoc, hc_v0]; exact congrArg Over.Hom.left h0_comp
  have h_kill_Y := (ctx.st2.hω₁ h_d_inf').2.1 hω_d1 hω_d2
  have h_id_1 : (Over.homMk (𝟙 _) (Category.id_comp _) : Over.mk ((New.specOver (DualNumber k) C).hom ≫ m_l) ⟶
        (Over.map m_l).obj (New.specOver (DualNumber k) C)) ≫
      (Over.homMk (𝟙 _) (Category.id_comp _) ≫ Y_v_τ) = Y_v_τ := Over.OverMorphism.ext (by simp [Category.id_comp])
  have h_id_tau : (Over.homMk (𝟙 _) (Category.id_comp _) : Over.mk ((New.specOver (DualNumber k) C).hom ≫ m_l) ⟶
        (Over.map m_l).obj (New.specOver (DualNumber k) C)) ≫
      hz_to_τ_gbc.pointEquiv (βstar • (ctx.c • y')) = βstar • (ctx.c • Y_v_τ) := by
    rw [map_smul, map_smul, hz_to_τ_gbc.pointEquiv.apply_symm_apply, New.ModuleObj.comp_smul,
      New.ModuleObj.comp_smul, h_id_1]
  rw [show Y_v_τ = d_C ≫ ctx.Y v_k from rfl, ← New.ModuleObj.comp_smul, h_kill_Y] at h_id_tau
  have h_id0 := congrArg Over.Hom.left h_id_tau
  rw [Over.comp_left] at h_id0; change 𝟙 _ ≫ _ = _ at h_id0; rw [Category.id_comp] at h_id0
  exact hz_to_τ_gbc.pointEquiv.injective <|
    (Over.OverMorphism.ext h_id0 : hz_to_τ_gbc.pointEquiv (βstar • (ctx.c • y')) = 0).trans
      hz_to_τ_gbc.pointEquiv.map_zero.symm

/-- **Separation (`hsep`)**: if `f₀ y l = 0` for all `y ∈ T₁(k)` and `fu l = 0`, then `l = 0`. -/
theorem hsep (l : Fin 2 → k) (hl_f₀ : ∀ y : carayolT₁Submodule X wE U k x₀_k k, ctx.f₀ y l = 0)
    (hl_fu : ctx.fu l = 0) : l = 0 := by
  have hl_all := fun (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] [Module.Finite k C]
    (y : carayolT₁Submodule X wE U k x₀_k C) ↦ hsep_all ctx l hl_f₀ hl_fu C y
  let z_l := sep_z_l τ_k l; let z₀ := sep_z₀ x₀_k
  have hqz := ctx.sep_hqz l; have hq₀ := sep_hq₀ (x₀_k := x₀_k); have hρ_zl := ctx.sep_hρ_zl l
  let βstar := star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))
  obtain ⟨G, _, hG, hG_agree⟩ := carayol_drinfeld_lift_agree hq₀ hqz (βstar * ctx.c)
    fun T y' hy' ↦ ctx.sep_hinf_kill l T y' hy' ctx.c (by rw [ctx.hx₀k_base_ring, ctx.hker_ρk]; exact ctx.hc_mem)
  have : New.IsIsogeny (ctx.c • 𝟙 z₀.groupScheme) := carayol_isIsogeny_smul_id z₀ ctx.hc_ne
  have : IsArtinianRing (DualNumber k) := IsArtinianRing.of_finite k (DualNumber k)
  obtain ⟨f_div, hf_add, hf_div⟩ := New.Variety.exists_isAdditive_comp_eq_of_isIsogeny (ctx.c • 𝟙 z₀.groupScheme) G
    (fun C _ _ _ _ _ y hy ↦ ctx.hsep_ker l hl_all G hG_agree C y hy)
  have hf_red : z₀.pullbackMap hq₀ ≫ f_div = βstar • z_l.pullbackMap hqz := by
    have : New.IsIsogeny (ctx.c • 𝟙 x₀_k.groupScheme) := carayol_isIsogeny_smul_id x₀_k ctx.hc_ne
    have : Epi ((Over.map (New.Variety.sqZeroReduction k k)).map (ctx.c • 𝟙 x₀_k.groupScheme)).left := by
      rw [Over.map_map_left]; infer_instance
    apply (Over.epi_of_epi_left ((Over.map (New.Variety.sqZeroReduction k k)).map (ctx.c • 𝟙 x₀_k.groupScheme))).left_cancellation
    have h_pull_smul {x' : CarayolThetaObject X (Spec (CommRingCat.of (DualNumber k)))}
        (hx' : New.Variety.sqZeroReduction k k ≫ x' = x₀_k) :
        (Over.map (New.Variety.sqZeroReduction k k)).map (ctx.c • 𝟙 x₀_k.groupScheme) ≫ x'.pullbackMap hx' =
          ctx.c • x'.pullbackMap hx' := by
      have bc := carayol_isGroupBaseChange_pullbackMap hx'
      rw [← New.IsGroupBaseChange.pointEquiv_apply (h := bc), map_smul, New.IsGroupBaseChange.pointEquiv_apply,
        (Over.map (New.Variety.sqZeroReduction k k)).map_id, Category.id_comp]
    have h_l : (ctx.c • z₀.pullbackMap hq₀) ≫ f_div = z₀.pullbackMap hq₀ ≫ ((ctx.c • 𝟙 z₀.groupScheme) ≫ f_div) := by
      rw [← Category.assoc, New.ModuleObj.comp_smul, Category.comp_id]
    have h_r : (Over.map (New.Variety.sqZeroReduction k k)).map (ctx.c • 𝟙 x₀_k.groupScheme) ≫
        (βstar • z_l.pullbackMap hqz) = (βstar * ctx.c) • z_l.pullbackMap hqz := by
      rw [New.ModuleObj.comp_smul, h_pull_smul hqz, ← smul_smul]
    rw [← Category.assoc, h_pull_smul hq₀, h_l, h_r, hf_div, hG]
  let f_div' : CarayolThetaObject.groupScheme (X := X)
      (New.specMap (algebraMap k (DualNumber k)) ≫ x₀_k) ⟶ (sep_z_l τ_k l).groupScheme := f_div
  have : New.IsAdditive f_div' := hf_add
  have h_eq_z : z₀ = z_l := carayol_eq_of_lift_star_sub ctx.hrig_k ctx.hcard_unit_k hqz hρ_zl ctx.hlev_kill
    (ctx.hx₀k_base_ring ▸ ctx.hb_ρk) ctx.hcop (by simpa [ctx.hx₀k_base_ring, ctx.hker_ρk] using ctx.hlev_cop)
    (fun T y hy c' hc' ↦ ctx.sep_hinf_kill l T y hy c' hc') f_div' hf_red
  exact ctx.hinj_k l h_eq_z.symm

include ctx in
/-- **Stage 5 contradiction**: `CarayolStep5Ctx` implies `False` via
`carayol_morita_finrank_tangent_le_one` on `Fin 2 → k`. -/
theorem step5_false : False := by
  let F_res := 𝓞 (cmCompositum F d) ⧸ RingHom.ker ρ₀_k
  have : (RingHom.ker ρ₀_k).IsMaximal := (RingHom.ker_isPrime ρ₀_k).isMaximal (by rw [ctx.hker_ρk]; exact wE.ne_bot)
  have : Finite F_res := Ideal.finiteQuotientOfFreeOfNeBot (RingHom.ker ρ₀_k) (by rw [ctx.hker_ρk]; exact wE.ne_bot)
  have hT_fin : Finite (carayolT₁Submodule X wE U k x₀_k k) := Nat.finite_of_card_ne_zero <| by
    have hq0 : Nat.card F_res ^ 2 ≠ 0 := pow_ne_zero 2 Nat.card_pos.ne'
    rw [ctx.hN_eq] at hq0; exact right_ne_zero_of_mul hq0
  have hle := carayol_morita_finrank_tangent_le_one (E := cmCompositum F d) ρ₀_k
    (by rw [ctx.hker_ρk]; exact wE.ne_bot) (M := Fin 2 → k) (T := carayolT₁Submodule X wE U k x₀_k k)
    (fun a ha x ↦ Subtype.ext (x.2.1 a (ctx.hker_ρk ▸ ha))) ctx.hN_eq ctx.hτ_fst ctx.hτ_snd ctx.hτ_pow
    ctx.hτ_dvd ctx.f₀ ctx.fu ctx.hfu_tan ctx.hfu_pow ctx.hsep
  have hfin : Module.finrank k (Fin 2 → k) = 2 := by simp
  omega
end
end CarayolStep5Ctx
alias carayol_step5_hsep := CarayolStep5Ctx.hsep
end Lib.HilbertGalois.Carayol
