module
public import Lib.HilbertGalois.Carayol.CarayolTangentDeformMap
import Lib.HilbertGalois.Carayol.CarayolTangentDrinfeldAux
import Lib.HilbertGalois.Carayol.CarayolTangentRankOne
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.ExtremalEpi
@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix
namespace Lib.HilbertGalois.Carayol
namespace CarayolStep5Ctx
section
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
  {D : QuatAlg F} {τ₀ : InfinitePlace F} {𝒪 : D.QuatOrder}
  {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
  {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ}
  {hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w}
  {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
  {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
  {M : Over (Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r N_T hw)))}
  {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH M.left
    (M.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw)))}
  {ηn : Spec (CommRingCat.of ℂ) ⟶ M.left} {z : UpperHalfPlane}
  {wE : New.FinPlace (cmCompositum F d)} {U : CarayolLocalMatrixUnits 𝒪 (wE.below F)}
  {b : ℤ} {k : Type} [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime]
  {x₀_k : CarayolThetaObject X (Spec (CommRingCat.of k))}
  {ρ₀_k : 𝓞 (cmCompositum F d) →+* k}
  {τ_k : CarayolThetaObject X (Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))))}
  (ctx : CarayolStep5Ctx τ₀ X ηn z wE U b k x₀_k ρ₀_k τ_k)

def sep_m_l (l : Fin 2 → k) :
    Spec (CommRingCat.of (DualNumber k)) ⟶
      Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))) :=
  New.specMap (TrivSqZeroExt.map (Module.Dual.eval k (Fin 2 → k) l)).toRingHom

def sep_z_l (τ_k : CarayolThetaObject X (Spec (CommRingCat.of
      (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))))) (l : Fin 2 → k) :
    CarayolThetaObject X (Spec (CommRingCat.of (DualNumber k))) :=
  sep_m_l l ≫ τ_k

def sep_z₀ (x₀_k : CarayolThetaObject X (Spec (CommRingCat.of k))) :
    CarayolThetaObject X (Spec (CommRingCat.of (DualNumber k))) :=
  New.specMap (algebraMap k (DualNumber k)) ≫ x₀_k

include ctx in
lemma sep_hqz (l : Fin 2 → k) : New.Variety.sqZeroReduction k k ≫ sep_z_l τ_k l = x₀_k := by
  have h_comm : New.Variety.sqZeroReduction k k ≫ sep_m_l l =
      New.Variety.sqZeroReduction k (Module.Dual k (Fin 2 → k)) := by
    dsimp only [New.Variety.sqZeroReduction, sep_m_l, New.specMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext x; simp
  rw [sep_z_l, ← Category.assoc, h_comm, ctx.hred_k]
omit [IsAlgClosed k] [Fact (ringChar k).Prime] in
lemma sep_hq₀ : New.Variety.sqZeroReduction k k ≫ sep_z₀ x₀_k = x₀_k := by
  dsimp only [sep_z₀, New.Variety.sqZeroReduction, New.specMap]
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h2 : CommRingCat.ofHom ((TrivSqZeroExt.fstHom k k k).toRingHom.comp (algebraMap k (DualNumber k))) = 𝟙 (CommRingCat.of k) := by ext x; simp
  rw [h2, Spec.map_id, Category.id_comp]
include ctx in
lemma sep_hρ_zl (l : Fin 2 → k) :
    sep_z_l τ_k l ≫ (M.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw))) =
    New.specMap (algebraMap k (DualNumber k)) ≫ x₀_k ≫
      (M.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw))) := by
  have h_left : sep_m_l l ≫ New.specMap (algebraMap k (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))) =
      New.specMap (algebraMap k (DualNumber k)) := by
    dsimp only [sep_m_l, New.specMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f : k →+* DualNumber k ↦ Spec.map (CommRingCat.ofHom f))
      (RingHom.ext fun c ↦ (TrivSqZeroExt.map (Module.Dual.eval k (Fin 2 → k) l)).commutes c)
  rw [sep_z_l, ← Category.assoc, Category.assoc (sep_m_l l) τ_k M.hom, ctx.hover_k,
    ← Category.assoc (sep_m_l l), ← Category.assoc, ← Category.assoc, h_left, Category.assoc]

private noncomputable def sep_z_to_τ (τ_k : CarayolThetaObject X (Spec (CommRingCat.of
    (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))))) (l : Fin 2 → k) :
    (Over.map (sep_m_l l)).obj (sep_z_l τ_k l).groupScheme ⟶ τ_k.groupScheme :=
  τ_k.pullbackMap (f := sep_m_l l) rfl

omit [IsAlgClosed k] [Fact (ringChar k).Prime] in
private lemma sep_hz_to_τ_gbc (τ_k : CarayolThetaObject X (Spec (CommRingCat.of
    (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))))) (l : Fin 2 → k) :
    New.IsGroupBaseChange (sep_m_l l) (sep_z_to_τ τ_k l) :=
  carayol_isGroupBaseChange_pullbackMap rfl

include ctx in
private lemma sep_hinf_kill_pt (l : Fin 2 → k) {A : CommRingCat} {a : Spec A ⟶ Spec (CommRingCat.of (DualNumber k))}
    (y₀ : Over.mk a ⟶ (sep_z_l τ_k l).groupScheme)
    (hy₀ : ∀ (B' : CommRingCat) (b' : Spec B' ⟶ Spec (CommRingCat.of k))
      (t : (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b') ⟶ Over.mk a), t ≫ y₀ = 0)
    {B' : CommRingCat} (ψ : A ⟶ B') (b' : Spec B' ⟶ Spec (CommRingCat.of k))
    (h_over : Spec.map ψ ≫ a = b' ≫ New.Variety.sqZeroReduction k k) (h_sq : New.IsSqZeroExt ψ)
    (c' : 𝓞 (cmCompositum F d)) (hc'0 : ρ₀_k c' = 0) :
    ((star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) * c') • y₀ = 0 := by
  have hquat_τ := carayol_pullback_quatAct_laws X τ_k
  let quatAct_τ : 𝒪.carrier → (τ_k.groupScheme ⟶ τ_k.groupScheme) := fun q ↦ (Over.pullback τ_k).map (X.quatAct q)
  have hz_to_τ_gbc := sep_hz_to_τ_gbc τ_k l
  have h_tiny : New.IsInfinitesimal ψ y₀ := by
    let f_T : (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b') ⟶ Over.mk a := Over.homMk (Spec.map ψ) h_over
    let g_T : Over.mk (Spec.map ψ ≫ a) ⟶ (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b') :=
      Over.homMk (𝟙 _) (by simpa using h_over.symm)
    have h_comp : (Over.homMk (Spec.map ψ) rfl : Over.mk (Spec.map ψ ≫ a) ⟶ Over.mk a) = g_T ≫ f_T :=
      Over.OverMorphism.ext (by simp [f_T, g_T])
    rw [New.IsInfinitesimal, h_comp, Category.assoc, hy₀ B' b' f_T, AddMonObj.comp_zero]
  let id_m : Over.mk (a ≫ sep_m_l l) ⟶ (Over.map (sep_m_l l)).obj (Over.mk a) := Over.homMk (𝟙 _) (Category.id_comp _)
  let id_m_inv : (Over.map (sep_m_l l)).obj (Over.mk a) ⟶ Over.mk (a ≫ sep_m_l l) :=
    Over.homMk (𝟙 _) (by simp)
  let y_τ : Over.mk (a ≫ sep_m_l l) ⟶ τ_k.groupScheme := id_m ≫ hz_to_τ_gbc.pointEquiv y₀
  have hy_τ_inf : New.IsInfinitesimal ψ y_τ := by
    let inc : Over.mk (Spec.map ψ ≫ a) ⟶ Over.mk a := Over.homMk (Spec.map ψ) rfl
    let ι : Over.mk (Spec.map ψ ≫ (a ≫ sep_m_l l)) ⟶ (Over.map (sep_m_l l)).obj (Over.mk (Spec.map ψ ≫ a)) :=
      Over.homMk (𝟙 _) (by simp)
    have h_fac : (Over.homMk (Spec.map ψ) rfl :
        Over.mk (Spec.map ψ ≫ (a ≫ sep_m_l l)) ⟶ Over.mk (a ≫ sep_m_l l)) ≫ id_m =
        ι ≫ (Over.map (sep_m_l l)).map inc :=
      Over.OverMorphism.ext (by simp [ι, inc, id_m])
    have h_zero : (Over.map (sep_m_l l)).map inc ≫ hz_to_τ_gbc.pointEquiv y₀ = 0 := by
      rw [New.IsGroupBaseChange.pointEquiv_apply, ← Category.assoc, ← Functor.map_comp,
        (h_tiny : inc ≫ y₀ = 0), ← New.IsGroupBaseChange.pointEquiv_apply]
      exact hz_to_τ_gbc.pointEquiv.map_zero
    rw [New.IsInfinitesimal]
    exact (Category.assoc _ id_m (hz_to_τ_gbc.pointEquiv y₀)).symm.trans <|
      (congrArg (· ≫ hz_to_τ_gbc.pointEquiv y₀) h_fac).trans <|
        (Category.assoc ι _ (hz_to_τ_gbc.pointEquiv y₀)).trans <|
          (congrArg (ι ≫ ·) h_zero).trans (AddMonObj.comp_zero ι)
  have hc'ρ : Spec.preimage (a ≫ sep_m_l l) (ctx.st2.ρ_τ c') = 0 := by
    have h1 : ctx.st2.ρ_τ c' = 0 := by rw [ctx.st2.hρ_τ_eq, RingHom.comp_apply, hc'0, map_zero]
    rw [h1, map_zero]
  have hω_0 : ctx.st2.ω₁ (c' • y_τ) = 0 := by rw [(ctx.st2.hω₁ hy_τ_inf).1 c', hc'ρ, zero_mul]
  have hω_q12 : ctx.st2.ω₁ ((c' • y_τ) ≫ quatAct_τ U.q₁₂) = 0 := by
    have hlin : New.IsLinear (quatAct_τ U.q₁₂) := hquat_τ.1 U.q₁₂
    have _ := hlin.toIsAddMonHom
    have hy_τ_q12 : New.IsInfinitesimal ψ (y_τ ≫ quatAct_τ U.q₁₂) := by
      rw [New.IsInfinitesimal]
      exact (Category.assoc _ y_τ (quatAct_τ U.q₁₂)).symm.trans
        ((congrArg (· ≫ quatAct_τ U.q₁₂) hy_τ_inf).trans (AddMonObj.zero_comp _))
    rw [hlin.smul_comp, (ctx.st2.hω₁ hy_τ_q12).1 c', hc'ρ, zero_mul]
  have h_bstar_0 : (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) • (c' • y_τ) = 0 :=
    (ctx.st2.hω₁ (hy_τ_inf.smul c')).2.1 hω_0 hω_q12
  rw [mul_smul]; apply hz_to_τ_gbc.pointEquiv.injective; rw [map_smul, map_smul, map_zero]
  have h_inv : id_m_inv ≫ id_m = 𝟙 _ := Over.OverMorphism.ext (Category.id_comp _)
  have h_y : id_m_inv ≫ y_τ = hz_to_τ_gbc.pointEquiv y₀ := by
    dsimp only [y_τ]; rw [← Category.assoc, h_inv, Category.id_comp]
  have h_id : (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) • (c' • hz_to_τ_gbc.pointEquiv y₀) =
      id_m_inv ≫ ((star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) • (c' • y_τ)) := by
    rw [New.ModuleObj.comp_smul, New.ModuleObj.comp_smul, h_y]
  rw [h_id, h_bstar_0, AddMonObj.comp_zero]

include ctx in
lemma sep_hinf_kill (l : Fin 2 → k)
    (T : Over (Spec (CommRingCat.of (DualNumber k)))) (y : T ⟶ (sep_z_l τ_k l).groupScheme)
    (hy_red : ∀ (B' : CommRingCat) (b' : Spec B' ⟶ Spec (CommRingCat.of k))
      (t : (Over.map (New.Variety.sqZeroReduction k k)).obj (Over.mk b') ⟶ T), t ≫ y = 0) :
    ∀ c' ∈ RingHom.ker (Spec.preimage (x₀_k ≫ (M.hom ≫ New.specMap
      (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw))))).hom,
      ((star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) * c') • y = 0 := by
  intro c' hc'
  refine Over.OverMorphism.ext (T.left.affineCover.hom_ext _ _ fun i_cov ↦ ?_)
  let U_cov := T.left.affineCover.X i_cov
  let e_cov : Spec Γ(U_cov, ⊤) ⟶ U_cov := U_cov.isoSpec.inv
  let t : Spec Γ(U_cov, ⊤) ⟶ T.left := e_cov ≫ T.left.affineCover.f i_cov
  obtain ⟨B', ψ, b', h_over, h_sq, -⟩ := New.Variety.exists_isReductionModEps (t ≫ T.hom)
  let τ_T : Over.mk (t ≫ T.hom) ⟶ T := Over.homMk t
  have h_kill_τ := ctx.sep_hinf_kill_pt l (τ_T ≫ y)
    (fun B₁ b₁ f₁ ↦ by rw [← Category.assoc, hy_red B₁ b₁ (f₁ ≫ τ_T)]) ψ b' h_over h_sq c'
    (by rw [← ctx.hx₀k_base_ring]; exact hc')
  have h_eq : t ≫ (((star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) * c') • y).left =
      t ≫ (0 : T ⟶ (sep_z_l τ_k l).groupScheme).left := by
    change (τ_T ≫ (((star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) * c') • y)).left = (τ_T ≫ 0).left
    rw [New.ModuleObj.comp_smul, h_kill_τ, AddMonObj.comp_zero]
  exact (cancel_epi e_cov).mp (by simpa [t, Category.assoc] using h_eq)

lemma sep_omega_v_pair {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C]
    {v_k : New.specOver k C ⟶ x₀_k.groupScheme} (hv_k : ctx.c • v_k = 0)
    (l : Fin 2 → k)
    (hl_all : ∀ (C' : Type) [CommRing C'] [Algebra k C'] [IsLocalRing C'] [Module.Finite k C']
      (y : carayolT₁Submodule X wE U k x₀_k C'), ctx.f C' y l = 0)
    [Module.Finite k C] :
    (ctx.st2.ω₁ (ctx.c • ctx.Y v_k)).fst = 0 ∧
    (ctx.st2.ω₁ (ctx.c • ctx.Y v_k)).snd l = 0 ∧
    (ctx.st2.ω₁ ((ctx.c • ctx.Y v_k) ≫ (Over.pullback τ_k).map (X.quatAct U.q₁₂))).fst = 0 ∧
    (ctx.st2.ω₁ ((ctx.c • ctx.Y v_k) ≫ (Over.pullback τ_k).map (X.quatAct U.q₁₂))).snd l = 0 := by
  let hquat_k := carayol_pullback_quatAct_laws X x₀_k
  let hquat_τ := carayol_pullback_quatAct_laws X τ_k
  let quatAct_k : 𝒪.carrier → (x₀_k.groupScheme ⟶ x₀_k.groupScheme) :=
    fun q ↦ (Over.pullback x₀_k).map (X.quatAct q)
  let quatAct_τ : 𝒪.carrier → (τ_k.groupScheme ⟶ τ_k.groupScheme) :=
    fun q ↦ (Over.pullback τ_k).map (X.quatAct q)
  have hqk_lin (q) : New.IsLinear (quatAct_k q) := hquat_k.1 q
  have hqk_add (q₁ q₂) : quatAct_k (q₁ + q₂) = quatAct_k q₁ + quatAct_k q₂ := hquat_k.2.1 q₁ q₂
  have hqk_mul (q₁ q₂) : quatAct_k (q₁ * q₂) = quatAct_k q₂ ≫ quatAct_k q₁ := hquat_k.2.2.1 q₁ q₂
  have hqτ_lin (q) : New.IsLinear (quatAct_τ q) := hquat_τ.1 q
  have hqτ_add (q₁ q₂) : quatAct_τ (q₁ + q₂) = quatAct_τ q₁ + quatAct_τ q₂ := hquat_τ.2.1 q₁ q₂
  have hqτ_mul (q₁ q₂) : quatAct_τ (q₁ * q₂) = quatAct_τ q₂ ≫ quatAct_τ q₁ := hquat_τ.2.2.1 q₁ q₂
  let fst_sq := CommRingCat.ofHom (TrivSqZeroExt.fstHom C C ((Fin 2 → k) →ₗ[k] C)).toRingHom
  have h_isSq_sq : New.IsSqZeroExt fst_sq := New.isSqZeroExt_fstHom
  let w : New.specOver k C ⟶ x₀_k.groupScheme := ctx.e_w • v_k
  have hw_wE : ∀ a ∈ wE.asIdeal, a • w = 0 := fun a ha ↦ by
    obtain ⟨k_d, hk_d⟩ := ctx.hew_dvd a ha
    rw [smul_smul, mul_comm a ctx.e_w, hk_d, mul_smul, smul_comm, hv_k, smul_zero]
  have hk_w {q : 𝒪.carrier} (hq : MemQuatOrderIdeal 𝒪 (wE.below F).asIdeal q) :
      w ≫ quatAct_k q = 0 := by
    obtain ⟨s_q, hs_mem, rfl⟩ := hq
    let f_w : 𝒪.carrier →+ (New.specOver k C ⟶ x₀_k.groupScheme) :=
      AddMonoidHom.mk' (fun r ↦ w ≫ quatAct_k r) fun q₁ q₂ ↦ by rw [hqk_add, AddMonObj.comp_add]
    change f_w (∑ p ∈ s_q, _) = 0; rw [map_sum]
    exact Finset.sum_eq_zero fun p hp ↦ by
      have hp1 : (algebraMap (𝓞 F) (𝓞 (cmCompositum F d))) p.1 ∈ wE.asIdeal :=
        (New.FinPlace.mem_comap (f := algebraMap F _)).mp (hs_mem p hp)
      change w ≫ quatAct_k (_ * p.2) = 0
      rw [hqk_mul, ← Category.assoc, show quatAct_k ⟨algebraMap F _ _, _⟩ = _ from hquat_k.2.2.2.2.1 p.1,
        New.ModuleObj.comp_smul, Category.comp_id, ← (hqk_lin p.2).smul_comp, hw_wE _ hp1, AddMonObj.zero_comp]
  have hsub_w (q₁ q₂ : 𝒪.carrier) :
      w ≫ quatAct_k (q₁ - q₂) = w ≫ quatAct_k q₁ - w ≫ quatAct_k q₂ :=
    (AddMonoidHom.mk' (fun q ↦ w ≫ quatAct_k q) fun a b ↦ by rw [hqk_add, AddMonObj.comp_add]).map_sub q₁ q₂
  let y₁ : carayolT₁Submodule X wE U k x₀_k C := ⟨w ≫ quatAct_k U.q₁₁,
    fun a ha ↦ by rw [← (hqk_lin U.q₁₁).smul_comp, hw_wE a ha, AddMonObj.zero_comp],
    by have h1 := hk_w U.idem₁₁; rwa [hsub_w, hqk_mul, ← Category.assoc, sub_eq_zero] at h1⟩
  let y₂ : carayolT₁Submodule X wE U k x₀_k C := ⟨w ≫ quatAct_k U.q₁₂,
    fun a ha ↦ by rw [← (hqk_lin U.q₁₂).smul_comp, hw_wE a ha, AddMonObj.zero_comp],
    by have h1 := hk_w U.mul₁₁₁₂; rwa [hsub_w, hqk_mul, ← Category.assoc, sub_eq_zero] at h1⟩
  have h_y1_0 : ctx.f C y₁ l = 0 := hl_all C y₁; have h_y2_0 : ctx.f C y₂ l = 0 := hl_all C y₂
  have hrel := carayol_quat_ideal_relations 𝒪 U
  have h_w_decomp : w = y₁.1 ≫ quatAct_k U.q₁₁ + y₂.1 ≫ quatAct_k U.q₂₁ := by
    have h_21 : y₂.1 ≫ quatAct_k U.q₂₁ = w ≫ quatAct_k U.q₂₂ := by
      have h1 := hk_w U.mul₂₁₁₂; rwa [hsub_w, hqk_mul, ← Category.assoc, sub_eq_zero] at h1
    have h_sum := hk_w U.sum_one
    rw [hsub_w, hqk_add, AddMonObj.comp_add, show quatAct_k 1 = 𝟙 _ from hquat_k.2.2.2.1, Category.comp_id, sub_eq_zero] at h_sum
    rw [y₁.2.2, h_21]; exact h_sum.symm
  let Z_split : Over.mk (New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C))) ⟶ τ_k.groupScheme :=
    ctx.Y y₁.1 ≫ quatAct_τ U.q₁₁ + ctx.Y y₂.1 ≫ quatAct_τ U.q₂₁
  have h_comm_q_τ (u : New.specOver k C ⟶ x₀_k.groupScheme) (q : 𝒪.carrier) :
      ctx.hq_k_gbc.pointEquiv (u ≫ quatAct_k q) = ctx.hq_k_gbc.pointEquiv u ≫ quatAct_τ q := by
    apply τ_k.isGroupBaseChange.pointEquiv.injective; rw [hquat_τ.2.2.2.2.2]
    apply Over.OverMorphism.ext
    have h1 := congrArg Over.Hom.left (hquat_k.2.2.2.2.2 u q)
    rw [Over.comp_left] at h1
    have h_pb : ∀ a : New.specOver k C ⟶ x₀_k.groupScheme,
        (τ_k.isGroupBaseChange.pointEquiv (ctx.hq_k_gbc.pointEquiv a)).left =
          (x₀_k.isGroupBaseChange.pointEquiv a).left := fun a ↦ by
      have hp := congrArg CommaMorphism.left (τ_k.isGroupBaseChange.pointEquiv.apply_symm_apply
        (Over.homMk (U := (Over.map τ_k).obj ((Over.map (New.Variety.sqZeroReduction k
          (Module.Dual k (Fin 2 → k)))).obj x₀_k.groupScheme)) (V := X.total)
          x₀_k.toFamily.left (by simp only [Over.map_obj_hom, Category.assoc, ctx.hred_k, x₀_k.toFamily.w])))
      simp only [New.IsGroupBaseChange.pointEquiv_apply, Over.comp_left] at hp ⊢
      change (τ_k.pullbackMap ctx.hred_k).left ≫ τ_k.toFamily.left = _ at hp
      change _ ≫ (τ_k.pullbackMap ctx.hred_k).left ≫ τ_k.toFamily.left = _; rw [hp]; rfl
    rw [Over.comp_left, h_pb, h_pb, h1]
  have hZ_split_lift : New.Variety.TangentBound.toSqZeroSpec C ≫ Z_split =
      ctx.hq_k_gbc.pointEquiv w := by
    rw [AddMonObj.comp_add, ← Category.assoc, ← Category.assoc, ctx.hY y₁.1, ctx.hY y₂.1,
      ← h_comm_q_τ y₁.1 U.q₁₁, ← h_comm_q_τ y₂.1 U.q₂₁, ← map_add, ← h_w_decomp]
  have h_ew_rho : Spec.preimage (New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C)))
      (ctx.st2.ρ_τ ctx.e_w) = 1 := by
    rw [New.specMap, Spec.preimage_map]
    have h_sub : ctx.e_w - 1 ∈ RingHom.ker ρ₀_k := ctx.hker_ρk.symm ▸ ctx.hew_sub
    have h_eq : ρ₀_k ctx.e_w = 1 := sub_eq_zero.mp (by simpa [RingHom.mem_ker] using h_sub)
    change New.Variety.TangentBound.sqZeroMap (M := Fin 2 → k) _ (ctx.st2.ρ_τ ctx.e_w) = 1
    rw [ctx.st2.hρ_τ_eq, RingHom.comp_apply, h_eq, map_one, map_one]
  have hinf_τ_comp {Z : Over.mk (New.specMap (New.Variety.TangentBound.sqZeroMap
      (Algebra.ofId k C))) ⟶ τ_k.groupScheme} (hZ : New.IsInfinitesimal fst_sq Z) {q : 𝒪.carrier} :
      New.IsInfinitesimal fst_sq (Z ≫ quatAct_τ q) := by
    have _ := (hqτ_lin q).toIsAddMonHom; rw [New.IsInfinitesimal, ← Category.assoc, hZ, AddMonObj.zero_comp]
  have h_toInf (Z : Over.mk (New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C))) ⟶
      τ_k.groupScheme) (hZ : New.Variety.TangentBound.toSqZeroSpec C ≫ Z = 0) :
      New.IsInfinitesimal fst_sq Z := by
    rw [New.IsInfinitesimal]
    let s := New.specMap (New.Variety.TangentBound.sqZeroMap (M := Fin 2 → k) (Algebra.ofId k C))
    let ι : Over.mk (Spec.map fst_sq ≫ (Over.mk s).hom) ⟶
        (Over.map (New.Variety.sqZeroReduction k (Module.Dual k (Fin 2 → k)))).obj
          (New.specOver k C) := Over.homMk (𝟙 _) (by
      rw [Category.id_comp]; exact (New.Variety.TangentBound.toSqZeroSpec (k := k) (M := Fin 2 → k) C).w.symm)
    have h_fac : (Over.homMk (Spec.map fst_sq) rfl : Over.mk (Spec.map fst_sq ≫ (Over.mk s).hom) ⟶ Over.mk s) =
        ι ≫ New.Variety.TangentBound.toSqZeroSpec C := Over.OverMorphism.ext (by simp [ι]; rfl)
    exact (congrArg (· ≫ Z) h_fac).trans ((Category.assoc ι _ Z).trans
      ((congrArg (ι ≫ ·) hZ).trans (AddMonObj.comp_zero ι)))
  have hc_v_inf : New.IsInfinitesimal fst_sq (ctx.c • ctx.Y v_k) :=
    h_toInf _ <| by rw [New.ModuleObj.comp_smul, ctx.hY, ← map_smul, hv_k, map_zero]
  have hc_w_inf : New.IsInfinitesimal fst_sq (ctx.c • ctx.Y w) :=
    h_toInf _ <| by rw [New.ModuleObj.comp_smul, ctx.hY, ← map_smul, hw_wE ctx.c ctx.hc_mem, map_zero]
  have hω_diff_pt {v_pt : New.specOver k C ⟶ x₀_k.groupScheme}
      (Z₁ Z₂ : Over.mk (New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C))) ⟶
        τ_k.groupScheme)
      (hZ₁ : New.Variety.TangentBound.toSqZeroSpec C ≫ Z₁ = ctx.hq_k_gbc.pointEquiv v_pt)
      (hZ₂ : New.Variety.TangentBound.toSqZeroSpec C ≫ Z₂ = ctx.hq_k_gbc.pointEquiv v_pt)
      (hZ₁_inf : New.IsInfinitesimal fst_sq (ctx.c • Z₁)) :
      ctx.st2.ω₁ (ctx.c • Z₁) = ctx.st2.ω₁ (ctx.c • Z₂) ∧
      ctx.st2.ω₁ ((ctx.c • Z₁) ≫ quatAct_τ U.q₁₂) =
        ctx.st2.ω₁ ((ctx.c • Z₂) ≫ quatAct_τ U.q₁₂) := by
    have h_diff : New.IsInfinitesimal fst_sq (Z₂ - Z₁) := h_toInf _ <| by
      rw [AddGrpObj.comp_sub, hZ₂, hZ₁, sub_self]
    have hcρ := ctx.hc_ρ_zero (C := C)
    have h_c_diff : ctx.st2.ω₁ (ctx.c • (Z₂ - Z₁)) = 0 := by
      rw [(ctx.st2.hω₁ h_diff).1 ctx.c, hcρ, zero_mul]
    have h_c_diff_q12 : ctx.st2.ω₁ ((ctx.c • (Z₂ - Z₁)) ≫ quatAct_τ U.q₁₂) = 0 := by
      rw [(hqτ_lin U.q₁₂).smul_comp, (ctx.st2.hω₁ (hinf_τ_comp h_diff)).1 ctx.c, hcρ, zero_mul]
    refine ⟨?_, ?_⟩
    · have h_add := (ctx.st2.hω₁ (h_diff.smul ctx.c)).2.2.1 hZ₁_inf
      rw [smul_sub, sub_add_cancel] at h_add; rw [h_add, ← smul_sub, h_c_diff, zero_add]
    · have h_add := (ctx.st2.hω₁ (hinf_τ_comp (q := U.q₁₂) (h_diff.smul ctx.c))).2.2.1
        (hinf_τ_comp (q := U.q₁₂) hZ₁_inf)
      rw [smul_sub, AddGrpObj.sub_comp, sub_add_cancel] at h_add
      rw [smul_sub, AddGrpObj.sub_comp] at h_c_diff_q12; rw [h_add, h_c_diff_q12, zero_add]
  have hc_ew_lift : New.Variety.TangentBound.toSqZeroSpec C ≫ (ctx.e_w • ctx.Y v_k) =
      ctx.hq_k_gbc.pointEquiv w := by rw [New.ModuleObj.comp_smul, ctx.hY, map_smul]
  have h_ew_pair := hω_diff_pt (ctx.Y w) (ctx.e_w • ctx.Y v_k) (ctx.hY w) hc_ew_lift hc_w_inf
  have h_split_pair := hω_diff_pt (ctx.Y w) Z_split (ctx.hY w) hZ_split_lift hc_w_inf
  have h_ew_Y : ctx.st2.ω₁ (ctx.c • (ctx.e_w • ctx.Y v_k)) = ctx.st2.ω₁ (ctx.c • ctx.Y v_k) := by
    rw [smul_comm ctx.c ctx.e_w, (ctx.st2.hω₁ hc_v_inf).1 ctx.e_w, h_ew_rho, one_mul]
  have h_ew_Y_q12 : ctx.st2.ω₁ ((ctx.c • (ctx.e_w • ctx.Y v_k)) ≫ quatAct_τ U.q₁₂) =
      ctx.st2.ω₁ ((ctx.c • ctx.Y v_k) ≫ quatAct_τ U.q₁₂) := by
    rw [smul_comm ctx.c ctx.e_w, (hqτ_lin U.q₁₂).smul_comp,
      (ctx.st2.hω₁ (hinf_τ_comp hc_v_inf)).1 ctx.e_w, h_ew_rho, one_mul]
  have h_Z1_lift : New.Variety.TangentBound.toSqZeroSpec C ≫ (ctx.Y y₁.1 ≫ quatAct_τ U.q₁₁) =
      ctx.hq_k_gbc.pointEquiv y₁.1 := by
    rw [← Category.assoc, ctx.hY y₁.1, ← h_comm_q_τ y₁.1 U.q₁₁, y₁.2.2]
  have h_Z1_eq := (hω_diff_pt (ctx.Y y₁.1) (ctx.Y y₁.1 ≫ quatAct_τ U.q₁₁) (ctx.hY y₁.1)
    h_Z1_lift (ctx.hc_Y_inf y₁)).1
  have hω₁_eq (Z : Over.mk (New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C))) ⟶
      τ_k.groupScheme) : ctx.st2.ω₁ Z = New.tangentCoords ctx.st2.z_τ
      (((star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) • Z) ≫ quatAct_τ U.q₁₁) ctx.st2.k₁ :=
    ctx.st2.hω₁_def Z
  have h_ukill {Z : Over.mk (New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C))) ⟶
      τ_k.groupScheme} (hZ : New.IsInfinitesimal fst_sq Z) {q} (hq : MemQuatOrderIdeal 𝒪 (wE.below F).asIdeal q) :
      ((star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) • Z) ≫ quatAct_τ q = 0 :=
    ctx.st2.h_u_kill_ω hZ hq
  have h_Z2_21_0 : ctx.st2.ω₁ (ctx.c • (ctx.Y y₂.1 ≫ quatAct_τ U.q₂₁)) = 0 := by
    rw [hω₁_eq, ← (hqτ_lin U.q₂₁).smul_comp, ← (hqτ_lin U.q₂₁).smul_comp, Category.assoc,
      ← hqτ_mul, h_ukill (ctx.hc_Y_inf y₂) hrel.2.1, ctx.st2.hω₁_zero (ψ := fst_sq)]; rfl
  have h_Z1_12_0 : ctx.st2.ω₁ ((ctx.c • (ctx.Y y₁.1 ≫ quatAct_τ U.q₁₁)) ≫ quatAct_τ U.q₁₂) = 0 := by
    rw [hω₁_eq, ← (hqτ_lin U.q₁₂).smul_comp, ← (hqτ_lin U.q₁₁).smul_comp, ← (hqτ_lin U.q₁₁).smul_comp]
    simp only [Category.assoc]
    rw [← hqτ_mul, ← hqτ_mul, mul_assoc, h_ukill (ctx.hc_Y_inf y₁) hrel.2.2.1, ctx.st2.hω₁_zero (ψ := fst_sq)]; rfl
  have h_Z2_12_eq : ctx.st2.ω₁ ((ctx.c • (ctx.Y y₂.1 ≫ quatAct_τ U.q₂₁)) ≫ quatAct_τ U.q₁₂) =
      ctx.st2.ω₁ (ctx.c • ctx.Y y₂.1) := by
    have hk := h_ukill (ctx.hc_Y_inf y₂) hrel.2.2.2
    have hsub_τ (q₁ q₂ : 𝒪.carrier) :
        ((star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) • (ctx.c • ctx.Y y₂.1)) ≫ quatAct_τ (q₁ - q₂) =
        ((star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) • (ctx.c • ctx.Y y₂.1)) ≫ quatAct_τ q₁ -
        ((star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) • (ctx.c • ctx.Y y₂.1)) ≫ quatAct_τ q₂ :=
      (AddMonoidHom.mk' (fun q ↦ ((star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) •
          (ctx.c • ctx.Y y₂.1)) ≫ quatAct_τ q) fun a b' ↦ by rw [hqτ_add, AddMonObj.comp_add]).map_sub q₁ q₂
    rw [hsub_τ, hqτ_mul, hqτ_mul, sub_eq_zero] at hk
    simp only [Category.assoc] at hk
    rw [hω₁_eq, hω₁_eq (ctx.c • ctx.Y y₂.1), ← (hqτ_lin U.q₁₂).smul_comp,
      ← (hqτ_lin U.q₂₁).smul_comp, ← (hqτ_lin U.q₂₁).smul_comp]
    simp only [Category.assoc]; rw [hk]
  have hc_Z1_inf : New.IsInfinitesimal fst_sq (ctx.c • (ctx.Y y₁.1 ≫ quatAct_τ U.q₁₁)) := by
    rw [← (hqτ_lin U.q₁₁).smul_comp]; exact hinf_τ_comp (ctx.hc_Y_inf y₁)
  have hc_Z2_inf : New.IsInfinitesimal fst_sq (ctx.c • (ctx.Y y₂.1 ≫ quatAct_τ U.q₂₁)) := by
    rw [← (hqτ_lin U.q₂₁).smul_comp]; exact hinf_τ_comp (ctx.hc_Y_inf y₂)
  have hω_v1 : ctx.st2.ω₁ (ctx.c • ctx.Y v_k) = ctx.st2.ω₁ (ctx.c • ctx.Y y₁.1) := by
    rw [← h_ew_Y, ← h_ew_pair.1, h_split_pair.1]; dsimp only [Z_split]
    rw [smul_add, (ctx.st2.hω₁ hc_Z1_inf).2.2.1 hc_Z2_inf, ← h_Z1_eq, h_Z2_21_0, add_zero]
  have hω_v2 : ctx.st2.ω₁ ((ctx.c • ctx.Y v_k) ≫ quatAct_τ U.q₁₂) = ctx.st2.ω₁ (ctx.c • ctx.Y y₂.1) := by
    have := (hqτ_lin U.q₁₂).toIsAddMonHom
    rw [← h_ew_Y_q12, ← h_ew_pair.2, h_split_pair.2]; dsimp only [Z_split]
    rw [smul_add, AddMonObj.add_comp, (ctx.st2.hω₁ (hinf_τ_comp hc_Z1_inf)).2.2.1 (hinf_τ_comp hc_Z2_inf),
      h_Z1_12_0, h_Z2_12_eq, zero_add]
  exact ⟨by rw [hω_v1]; exact ctx.h_ω₁_cY_fst y₁, by rw [hω_v1]; exact h_y1_0,
    by rw [hω_v2]; exact ctx.h_ω₁_cY_fst y₂, by rw [hω_v2]; exact h_y2_0⟩

end

end CarayolStep5Ctx

end Lib.HilbertGalois.Carayol
