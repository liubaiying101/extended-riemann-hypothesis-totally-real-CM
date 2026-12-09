module

public import Lib.HilbertGalois.Carayol.CarayolLevelCoverBase
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverRing
import Lib.HilbertGalois.Carayol.CarayolLevelCoverTangent
import Lib.HilbertGalois.Carayol.CarayolTangentLieChart

/-!
# Blocker B (Part 4): Infinitesimal Torsion Vanishing & Tangent Bound on Level Covers

Proves:
1. `carayol_infinitesimal_eq_zero_of_smul_eq_zero_of_isUnit_lieDet`: an infinitesimal point
   `δ : Over.mk t_ε ⟶ X.total` killed by `α_lev : 𝓞 E_d` vanishes whenever `carayolLieDet α_lev`
   maps to a unit in the residue field `k`.
2. `carayol_levelCover_tangent_le_one`: on a level-cover `ReducedClosure` `C` inside
   `∏_{Option (Fin s)} A₀_tot` over `Spec R'` whose extra projections are killed by `α_lev` and
   whose `none` projection is the zero section, every `k`-point satisfies `Module.finrank k T ≤ 1`!
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing
open MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section InfinitesimalTorsionKill

/-- An infinitesimal point `δ` of `pkg.X.total` over `k[ε]` (`TrivSqZeroExt k k`) annihilated by
`α_lev : 𝓞 E_d` vanishes whenever `carayolLieDet α_lev` maps to a unit in `k`. -/
theorem carayol_infinitesimal_eq_zero_of_smul_eq_zero_of_isUnit_lieDet
    {D : QuatAlg F} {τ₀ : InfinitePlace F} {hindef : D.IsIndefiniteCurveQuat τ₀}
    {𝒪 : D.QuatOrder} {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    (pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad)
    {k : Type} [Field k]
    {t_k : Spec (CommRingCat.of k) ⟶ pkg.G.base.left}
    {α_lev : 𝓞 (cmCompositum F d)}
    (hdet_unit : IsUnit ((Spec.preimage (t_k ≫ pkg.G.base.hom)).hom
      (algebraMap (𝓞 (cmCompositum F d)) _ (carayolLieDet (F := F) α_lev))))
    {δ : letI := pkg.hfinJ; letI := pkg.hModI
      Over.mk (New.specMap (algebraMap k (TrivSqZeroExt k k)) ≫ t_k) ⟶ pkg.X.total}
    (hinf : letI := pkg.hfinJ; letI := pkg.hModI
      New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) δ)
    (hkill : letI := pkg.hfinJ; letI := pkg.hModI; α_lev • δ = 0) :
    δ = 0 := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  have hκ_rw (n : carayolSimilAdelic D d × UpperHalfPlane) : pkg.hκ.mp (pkg.hκ.symm.mp n) = n := by
    simp only [eq_mp_eq_cast, cast_cast, cast_eq]
  let E := cmCompositum F d
  let g := carayolAbelianDim F
  let x₀_pt : pkg.G.base.left := t_k (closedPoint (CommRingCat.of k))
  let B_G : CommRingCat := pkg.G.base.left.presheaf.stalk x₀_pt
  let s_G : Spec B_G ⟶ pkg.G.base.left := pkg.G.base.left.fromSpecStalk x₀_pt
  have _ : IsLocalRing B_G := inferInstance
  obtain ⟨V_G, z_G, mE_G, -, hmE_lie, -⟩ := carayol_exists_lieChart_with_quatAct pkg.X s_G
  have _ := pkg.hι_fin
  have _ (i : pkg.ι) : New.IsFullRankLattice
      (carayolBetaPeriodLattice 𝒪 d pkg.P_pel.α Q pkg.b
        (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1))
          (pkg.j i).1) (pkg.j i).2) :=
    carayolBetaPeriodLattice_isFullRank hindef 𝒪 d pkg.P_pel.α Q pkg.b _ _
  have he_hol_all (i : pkg.ι) : New.HolomorphicAt (fun w ↦ (pkg.e (pkg.hκ.symm.mp (pkg.j i)) w).left) 0 := by
    intro U f hf hL
    have h0 := (pkg.h_hol (pkg.j i).1 (pkg.j i).2).2 0 hf (by simpa [(pkg.j i).2.im_pos, Prod.mk.eta] using hL)
    have hmap : ContinuousAt (fun w : carayolTangentSpace F ↦ (((pkg.j i).2 : ℂ), w)) 0 :=
      continuousAt_const.prodMk continuousAt_id
    refine ⟨(hmap.eventually h0.1).mono fun w hw ↦ by
        simpa [(pkg.j i).2.im_pos, Prod.mk.eta] using hw, ?_⟩
    have ha := h0.2.comp (f := fun w : carayolTangentSpace F ↦ (((pkg.j i).2 : ℂ), w))
      (analyticAt_const.prod analyticAt_id)
    simpa [Function.comp_def, (pkg.j i).2.im_pos, Prod.mk.eta] using ha
  have hdet_BG : (mE_G α_lev).det =
      ((Spec.preimage (s_G ≫ pkg.G.base.hom)).hom.comp (algebraMap (𝓞 E) _))
        (carayolLieDet (F := F) α_lev) :=
    carayol_lieChart_det_eq_carayolLieDet pkg.X pkg.h_dense
      (fun i ↦ pkg.h_over (pkg.hκ.symm.mp (pkg.j i)))
      (fun i ↦ (pkg.j i).2)
      (fun i ↦ pkg.e (pkg.hκ.symm.mp (pkg.j i)))
      (fun i u ↦ by have h := pkg.he_ker (pkg.hκ.symm.mp (pkg.j i)) u; rwa [hκ_rw (pkg.j i)] at h)
      (fun i c u ↦ by have h := pkg.he_smul (pkg.hκ.symm.mp (pkg.j i)) c u; rwa [hκ_rw (pkg.j i)] at h)
      he_hol_all x₀_pt hmE_lie α_lev
  let φ_k : B_G ⟶ CommRingCat.of k := Scheme.stalkClosedPointTo t_k
  have hφ_k : Spec.map φ_k ≫ s_G = t_k := Scheme.Spec_stalkClosedPointTo_fromSpecStalk t_k
  let inl_k : CommRingCat.of k ⟶ CommRingCat.of (TrivSqZeroExt k k) :=
    CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k))
  let φ_ε : B_G ⟶ CommRingCat.of (TrivSqZeroExt k k) := φ_k ≫ inl_k
  have hφ_ε : Spec.map φ_ε ≫ s_G = New.specMap (algebraMap k (TrivSqZeroExt k k)) ≫ t_k := by
    rw [Spec.map_comp, Category.assoc, hφ_k]
  have hdet_k_unit : IsUnit ((mE_G α_lev).map φ_k.hom).det := by
    rw [show ((mE_G α_lev).map φ_k.hom).det = φ_k.hom (mE_G α_lev).det from
      (RingHom.map_det φ_k.hom (mE_G α_lev)).symm, hdet_BG]
    have hcomp : φ_k.hom.comp (Spec.preimage (s_G ≫ pkg.G.base.hom)).hom =
        (Spec.preimage (t_k ≫ pkg.G.base.hom)).hom := by
      ext r
      have h1 : Spec.map (Spec.preimage (s_G ≫ pkg.G.base.hom) ≫ φ_k) = t_k ≫ pkg.G.base.hom := by
        rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, hφ_k]
      have h2 := congrArg Spec.preimage h1
      rw [Spec.preimage_map] at h2
      exact congrArg (fun f : _ ⟶ CommRingCat.of k ↦ f.hom r) h2
    have hval := RingHom.congr_fun hcomp (algebraMap (𝓞 E) _ (carayolLieDet (F := F) α_lev))
    change IsUnit ((φ_k.hom.comp (Spec.preimage (s_G ≫ pkg.G.base.hom)).hom)
      (algebraMap (𝓞 E) _ (carayolLieDet (F := F) α_lev)))
    rw [hval]
    exact hdet_unit
  have hmat_unit : IsUnit ((mE_G α_lev).map φ_k.hom) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet_k_unit
  obtain ⟨u_mat, hu_mat⟩ := hmat_unit
  let invM : Matrix (Fin g) (Fin g) (TrivSqZeroExt k k) := (u_mat⁻¹ : _).val.map inl_k.hom
  have hinv_mul : invM * (mE_G α_lev).map φ_ε.hom = 1 := by
    have h1 : (mE_G α_lev).map φ_ε.hom = ((mE_G α_lev).map φ_k.hom).map inl_k.hom :=
      Matrix.ext fun _ _ ↦ rfl
    rw [h1, ← Matrix.map_mul (f := inl_k.hom)]
    have h2 : (u_mat⁻¹ : _).val * (mE_G α_lev).map φ_k.hom = 1 := by
      rw [← hu_mat, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [h2]
    exact Matrix.map_one inl_k.hom (map_zero _) (map_one _)
  have hlie_ε := hmE_lie hφ_ε
  have h_in : New.LandsIn (0 : Over.mk (New.specMap (algebraMap k (TrivSqZeroExt k k)) ≫ t_k) ⟶ pkg.X.total).left V_G :=
    (hlie_ε.2 (φ := 𝟙 _) (by rw [Spec.map_id, Category.id_comp])).1
  have h_smul : New.tangentCoords z_G (α_lev • δ) =
      ((mE_G α_lev).map φ_ε.hom) *ᵥ New.tangentCoords z_G δ := by
    simpa using ((hlie_ε.2 (φ := 𝟙 _) (by rw [Spec.map_id, Category.id_comp])).2 hinf).1 α_lev
  have htc0 : New.tangentCoords z_G δ = 0 := by
    have hmul0 : ((mE_G α_lev).map φ_ε.hom) *ᵥ New.tangentCoords z_G δ = 0 := by
      rw [← h_smul, hkill, New.tangentCoords_zero]
    calc New.tangentCoords z_G δ
        = (1 : Matrix (Fin g) (Fin g) (TrivSqZeroExt k k)) *ᵥ New.tangentCoords z_G δ :=
          (Matrix.one_mulVec _).symm
      _ = invM *ᵥ (((mE_G α_lev).map φ_ε.hom) *ᵥ New.tangentCoords z_G δ) := by
          rw [← hinv_mul, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
  have h0_inf : New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)
      (0 : Over.mk (New.specMap (algebraMap k (TrivSqZeroExt k k)) ≫ t_k) ⟶ pkg.X.total) :=
    AddMonObj.comp_zero _
  exact (hlie_ε.1.existsUnique_tangentCoords_eq h_in New.isSqZeroExt_fstHom 0 (fun _ ↦ map_zero _)).unique
    ⟨hinf, htc0⟩ ⟨h0_inf, New.tangentCoords_zero⟩

end InfinitesimalTorsionKill

section ReducedClosureTangentBound

/-- Tangent bound `Module.finrank k T ≤ 1` for a level cover `M_Y` over `Spec R'` mapping to a
smooth relative-dimension-1 base `M₀` over `Spec R'` and embedded into `M₀ × A^s` with `α_lev`-torsion
sections. -/
theorem carayol_levelCover_tangent_le_one
    {D : QuatAlg F} {τ₀ : InfinitePlace F} {hindef : D.IsIndefiniteCurveQuat τ₀}
    {𝒪 : D.QuatOrder} {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    (pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad)
    {R' : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    {α_lev : 𝓞 (cmCompositum F d)}
    (hR_le : carayolGoodLocRing D d S_bad pkg.r
        (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) pkg.hw ≤ R')
    (hdet_R' : IsUnit (algebraMap (𝓞 (cmCompositum F d)) R' (carayolLieDet (F := F) α_lev)))
    {M₀ : Over (Spec (CommRingCat.of R'))} [SmoothOfRelativeDimension 1 M₀.hom]
    (π_M_R : M₀.left ⟶ pkg.G.base.left)
    (hπ_M_R : π_M_R ≫ pkg.G.base.hom = M₀.hom ≫ New.specMap (Subalgebra.inclusion hR_le).toRingHom)
    {s : ℕ} {M_Y : Over (Spec (CommRingCat.of R'))}
    (π_M0 : M_Y ⟶ M₀)
    (p_extra : letI := pkg.hfinJ; letI := pkg.hModI
      Fin s → (Over.mk (π_M0.left ≫ π_M_R) ⟶ pkg.X.total))
    (hp_kill : letI := pkg.hfinJ; letI := pkg.hModI; ∀ j : Fin s, α_lev • p_extra j = 0)
    (hsep : ∀ {Z : Over (Spec (CommRingCat.of R'))} {f₁ f₂ : Z ⟶ M_Y},
      f₁ ≫ π_M0 = f₂ ≫ π_M0 →
      (∀ j : Fin s, f₁.left ≫ (p_extra j).left = f₂.left ≫ (p_extra j).left) →
      f₁ = f₂)
    {k : Type} [Field k] (t : Spec (CommRingCat.of k) ⟶ M_Y.left)
    (T : ModuleCat k)
    (τ : Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k T))) ⟶ M_Y.left)
    (hred : New.Variety.sqZeroReduction k (Module.Dual k T) ≫ τ = t)
    (hover : τ ≫ M_Y.hom =
      New.specMap (algebraMap k (TrivSqZeroExt k (Module.Dual k T))) ≫ t ≫ M_Y.hom)
    (hinj : ∀ l : T,
      New.specMap (TrivSqZeroExt.map (Module.Dual.eval k T l)).toRingHom ≫ τ =
        New.specMap (algebraMap k (TrivSqZeroExt k k)) ≫ t → l = 0) :
    Module.finrank k T ≤ 1 := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let t₀ : Spec (CommRingCat.of k) ⟶ M₀.left := t ≫ π_M0.left
  let τ₀_map : Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k T))) ⟶ M₀.left := τ ≫ π_M0.left
  refine finrank_le_one_of_smoothOfRelativeDimension_one (M := M₀) t₀ T τ₀_map
    (by rw [← Category.assoc, hred])
    (by simp only [τ₀_map, t₀, Category.assoc, π_M0.w]; exact hover)
    (fun l hl ↦ hinj l ?_)
  let v_l : Spec (CommRingCat.of (TrivSqZeroExt k k)) ⟶
      Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k T))) :=
    New.specMap (TrivSqZeroExt.map (Module.Dual.eval k T l)).toRingHom
  let inl_s : Spec (CommRingCat.of (TrivSqZeroExt k k)) ⟶ Spec (CommRingCat.of k) :=
    New.specMap (algebraMap k (TrivSqZeroExt k k))
  let fst_s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (TrivSqZeroExt k k)) :=
    New.specMap (TrivSqZeroExt.fstHom k k k).toRingHom
  have hfst_inl : fst_s ≫ inl_s = 𝟙 (Spec (CommRingCat.of k)) := by
    have h1 : CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k)) ≫
        CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom = 𝟙 _ := by
      ext x; rfl
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, h1, Spec.map_id]
  have hfst_vl : fst_s ≫ v_l = New.Variety.sqZeroReduction k (Module.Dual k T) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]; congr 1; ext x
    have hx : x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd := by
      cases x; exact Prod.ext (add_zero _).symm (zero_add _).symm
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    change TrivSqZeroExt.fst (TrivSqZeroExt.map _ (TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd)) =
      TrivSqZeroExt.fst (TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd)
    simp only [map_add, TrivSqZeroExt.map_inl, TrivSqZeroExt.map_inr,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr]
  let τ_l : Spec (CommRingCat.of (TrivSqZeroExt k k)) ⟶ M_Y.left := v_l ≫ τ
  let t_c : Spec (CommRingCat.of (TrivSqZeroExt k k)) ⟶ M_Y.left := inl_s ≫ t
  have hτl_M0 : τ_l ≫ π_M0.left = t_c ≫ π_M0.left := by
    simp only [τ_l, t_c, v_l, inl_s, τ₀_map, t₀, Category.assoc] at hl ⊢; exact hl
  have hτl_hom : τ_l ≫ M_Y.hom = t_c ≫ M_Y.hom := by
    calc τ_l ≫ M_Y.hom = (τ_l ≫ π_M0.left) ≫ M₀.hom := by rw [Category.assoc τ_l π_M0.left M₀.hom, π_M0.w]
      _ = (t_c ≫ π_M0.left) ≫ M₀.hom := by rw [hτl_M0]
      _ = t_c ≫ M_Y.hom := by rw [Category.assoc t_c π_M0.left M₀.hom, π_M0.w]
  let Z : Over (Spec (CommRingCat.of R')) := Over.mk (t_c ≫ M_Y.hom)
  let f₁ : Z ⟶ M_Y := Over.homMk τ_l hτl_hom
  let f₂ : Z ⟶ M_Y := Over.homMk t_c rfl
  suffices h_eq : f₁ = f₂ from congrArg CommaMorphism.left h_eq
  refine hsep (Over.OverMorphism.ext hτl_M0) (fun j ↦ ?_)
  let t_G : Spec (CommRingCat.of k) ⟶ pkg.G.base.left := t₀ ≫ π_M_R
  have hdet_k : IsUnit ((Spec.preimage (t_G ≫ pkg.G.base.hom)).hom
      (algebraMap (𝓞 (cmCompositum F d)) _ (carayolLieDet (F := F) α_lev))) := by
    have hfac : t_G ≫ pkg.G.base.hom = (t ≫ M_Y.hom) ≫ New.specMap (Subalgebra.inclusion hR_le).toRingHom := by
      calc t_G ≫ pkg.G.base.hom = t₀ ≫ (π_M_R ≫ pkg.G.base.hom) := Category.assoc _ _ _
        _ = t₀ ≫ M₀.hom ≫ New.specMap (Subalgebra.inclusion hR_le).toRingHom := by rw [hπ_M_R]
        _ = (t ≫ (π_M0.left ≫ M₀.hom)) ≫ New.specMap (Subalgebra.inclusion hR_le).toRingHom := by
            simp only [t₀, Category.assoc]
        _ = (t ≫ M_Y.hom) ≫ New.specMap (Subalgebra.inclusion hR_le).toRingHom := by rw [π_M0.w]
    have hpre : Spec.preimage (t_G ≫ pkg.G.base.hom) =
        CommRingCat.ofHom (Subalgebra.inclusion hR_le).toRingHom ≫ Spec.preimage (t ≫ M_Y.hom) := by
      apply Spec.map_injective; simp [New.specMap, hfac]
    have hval : (Spec.preimage (t_G ≫ pkg.G.base.hom)).hom
        (algebraMap (𝓞 (cmCompositum F d)) _ (carayolLieDet (F := F) α_lev)) =
        (Spec.preimage (t ≫ M_Y.hom)).hom
          (algebraMap (𝓞 (cmCompositum F d)) R' (carayolLieDet (F := F) α_lev)) := by
      rw [hpre]; rfl
    rw [hval]
    exact hdet_R'.map (Spec.preimage (t ≫ M_Y.hom)).hom
  let base_ε : Spec (CommRingCat.of (TrivSqZeroExt k k)) ⟶ pkg.G.base.left := inl_s ≫ t_G
  have hτl_G : τ_l ≫ π_M0.left ≫ π_M_R = base_ε := by
    rw [← Category.assoc, hτl_M0]; simp [base_ε, t_c, t_G, t₀, Category.assoc]
  have htc_G : t_c ≫ π_M0.left ≫ π_M_R = base_ε := by
    simp [base_ε, t_c, t_G, t₀, Category.assoc]
  let P_j : Over.mk base_ε ⟶ pkg.X.total :=
    Over.homMk (τ_l ≫ (p_extra j).left) (by rw [Category.assoc, (p_extra j).w]; exact hτl_G)
  let Q_j : Over.mk base_ε ⟶ pkg.X.total :=
    Over.homMk (t_c ≫ (p_extra j).left) (by rw [Category.assoc, (p_extra j).w]; exact htc_G)
  have hP_kill : α_lev • P_j = 0 := by
    let uP : Over.mk base_ε ⟶ Over.mk (π_M0.left ≫ π_M_R) := Over.homMk τ_l hτl_G
    have h1 : P_j = uP ≫ p_extra j := Over.OverMorphism.ext rfl
    rw [h1, ← New.ModuleObj.comp_smul, hp_kill j, AddMonObj.comp_zero]
  have hQ_kill : α_lev • Q_j = 0 := by
    let uQ : Over.mk base_ε ⟶ Over.mk (π_M0.left ≫ π_M_R) := Over.homMk t_c htc_G
    have h1 : Q_j = uQ ≫ p_extra j := Over.OverMorphism.ext rfl
    rw [h1, ← New.ModuleObj.comp_smul, hp_kill j, AddMonObj.comp_zero]
  have hPQ_fst : fst_s ≫ P_j.left = fst_s ≫ Q_j.left := by
    change fst_s ≫ τ_l ≫ (p_extra j).left = fst_s ≫ t_c ≫ (p_extra j).left
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ (p_extra j).left) <|
      calc fst_s ≫ τ_l = (fst_s ≫ v_l) ≫ τ := by simp [τ_l, Category.assoc]
        _ = t := by rw [hfst_vl, hred]
        _ = fst_s ≫ t_c := by simp [t_c, ← Category.assoc, hfst_inl]
  have hδ_inf : New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) (P_j - Q_j) := by
    let ι_fst : Over.mk (fst_s ≫ base_ε) ⟶ Over.mk base_ε := Over.homMk fst_s rfl
    have hcomp : ι_fst ≫ (P_j - Q_j) = 0 := by
      rw [AddGrpObj.comp_sub, sub_eq_zero]
      exact Over.OverMorphism.ext hPQ_fst
    exact hcomp
  have hδ_zero : P_j - Q_j = 0 :=
    carayol_infinitesimal_eq_zero_of_smul_eq_zero_of_isUnit_lieDet pkg hdet_k hδ_inf
      (by rw [smul_sub, hP_kill, hQ_kill, sub_self])
  have hPQ : P_j = Q_j := sub_eq_zero.mp hδ_zero
  exact congrArg CommaMorphism.left hPQ

end ReducedClosureTangentBound

end Lib.HilbertGalois.Carayol
