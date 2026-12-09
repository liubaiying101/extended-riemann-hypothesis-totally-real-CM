module

public import Lib.HilbertGalois.Carayol.CarayolTangentStep2Data
public import Lib.Shimura.Deformation.TangentBound
public import Lib.HilbertGalois.Carayol.CarayolTangentBaseChange
public import Lib.HilbertGalois.Carayol.CarayolTangentRankOne
import TauCeti.RingTheory.TrivSqZeroExt

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

section T₁Submodule
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
  {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
  {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
  {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
  {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
  (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ)
  (wE : New.FinPlace (cmCompositum F d)) (U : CarayolLocalMatrixUnits 𝒪 (wE.below F))
  (k : Type) [Field k] (x₀_k : CarayolThetaObject X (Spec (CommRingCat.of k)))

/-- The `𝓞 E`-submodule of `wE`-torsion points fixed by `U.q₁₁` in `x₀_k.groupScheme(C)`. -/
def carayolT₁Submodule (C : Type) [CommRing C] [Algebra k C] :
    Submodule (𝓞 (cmCompositum F d)) (New.specOver k C ⟶ x₀_k.groupScheme) :=
  let quatAct₁₁ : x₀_k.groupScheme ⟶ x₀_k.groupScheme := (Over.pullback x₀_k).map (X.quatAct U.q₁₁)
  let hlin := (carayol_pullback_quatAct_laws X x₀_k).1 U.q₁₁
  letI := hlin.toIsAddMonHom
  { carrier := { y | (∀ a ∈ wE.asIdeal, a • y = 0) ∧ y ≫ quatAct₁₁ = y }
    zero_mem' := ⟨fun a _ ↦ smul_zero a, AddMonObj.zero_comp _⟩
    add_mem' hx hy := ⟨fun a ha ↦ by rw [smul_add, hx.1 a ha, hy.1 a ha, add_zero],
      by rw [AddMonObj.add_comp, hx.2, hy.2]⟩
    smul_mem' a x hx := ⟨fun b hb ↦ by rw [smul_comm, hx.1 b hb, smul_zero], by
      have h1 : (a • x) ≫ quatAct₁₁ = a • (x ≫ quatAct₁₁) := hlin.smul_comp a x
      rw [h1, hx.2]⟩ }

omit [NumberField.IsTotallyReal F] in
lemma carayolT₁Submodule_precomp {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {wE : New.FinPlace (cmCompositum F d)} {U : CarayolLocalMatrixUnits 𝒪 (wE.below F)}
    {k : Type} [Field k] {x₀_k : CarayolThetaObject X (Spec (CommRingCat.of k))}
    {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C']
    (ψ : C →ₐ[k] C') (y : carayolT₁Submodule X wE U k x₀_k C) :
    New.specOver.map ψ ≫ y.1 ∈ carayolT₁Submodule X wE U k x₀_k C' := by
  refine ⟨fun a ha ↦ by rw [← New.ModuleObj.comp_smul, y.2.1 a ha, AddMonObj.comp_zero], ?_⟩
  let quatAct₁₁ : x₀_k.groupScheme ⟶ x₀_k.groupScheme := (Over.pullback x₀_k).map (X.quatAct U.q₁₁)
  change (New.specOver.map ψ ≫ y.1) ≫ quatAct₁₁ = New.specOver.map ψ ≫ y.1
  rw [Category.assoc, y.2.2]

end T₁Submodule

/-- Context bundling the Stage 1–4 objects and hypotheses needed for Stage 5 of
`carayol_arc_finrank_tangent_le_one`. -/
structure CarayolStep5Ctx {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Algebra F New.Ω] {D : QuatAlg F} (τ₀ : InfinitePlace F) {𝒪 : D.QuatOrder}
    {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ} {hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w}
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {M : Over (Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r N_T hw)))}
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH M.left
      (M.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw))))
    (ηn : Spec (CommRingCat.of ℂ) ⟶ M.left) (z : UpperHalfPlane)
    (wE : New.FinPlace (cmCompositum F d)) (U : CarayolLocalMatrixUnits 𝒪 (wE.below F))
    (b : ℤ) (k : Type) [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime]
    (x₀_k : CarayolThetaObject X (Spec (CommRingCat.of k))) (ρ₀_k : 𝓞 (cmCompositum F d) →+* k)
    (τ_k : CarayolThetaObject X (Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))))) where
  st2 : CarayolStep2Data τ₀ X ηn z wE U b k x₀_k ρ₀_k τ_k
  hred_k : New.Variety.sqZeroReduction k (Module.Dual k (Fin 2 → k)) ≫ τ_k = x₀_k
  hover_k : τ_k ≫ M.hom =
    New.specMap (algebraMap k (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))) ≫ x₀_k ≫ M.hom
  hinj_k : ∀ l : Fin 2 → k,
    New.specMap (TrivSqZeroExt.map (Module.Dual.eval k (Fin 2 → k) l)).toRingHom ≫ τ_k =
      New.specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀_k → l = 0
  hx₀k_base_ring : (Spec.preimage (x₀_k ≫ (M.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d))
    (carayolGoodLocRing D d S_bad r N_T hw))))).hom = ρ₀_k
  hker_ρk : RingHom.ker ρ₀_k = wE.asIdeal
  hb_ρk : ρ₀_k (carayolHalfInt F d - b) = 0
  hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
    (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d)))
  c : 𝓞 (cmCompositum F d)
  hc_mem : c ∈ wE.asIdeal
  hc_ne : c ≠ 0
  e_w : 𝓞 (cmCompositum F d)
  hew_sub : e_w - 1 ∈ wE.asIdeal
  hew_dvd : ∀ a ∈ wE.asIdeal, c ∣ e_w * a
  hrig_k : CarayolHasSpanningCoords (X := X) x₀_k
  hcard_unit_k : IsUnit (Nat.card H : k)
  levInt : 𝓞 (cmCompositum F d)
  hlev_kill : ∀ l : Lev, levInt • l = 0
  hlev_cop : Ideal.span {levInt} ⊔ wE.asIdeal *
    Ideal.span {(ringChar k : 𝓞 (cmCompositum F d)), star (carayolHalfInt F d) - b} = ⊤
  S₁_k : Type
  [hS₁_ring : CommRing S₁_k]
  [hS₁_alg : Algebra k S₁_k]
  [hS₁_fin : Module.Finite k S₁_k]
  h_e_S1 : ∀ (C : Type) [CommRing C] [Algebra k C], (S₁_k →ₐ[k] C) ≃ carayolT₁Submodule X wE U k x₀_k C
  e_S1_nat : ∀ {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C']
    (ψ : C →ₐ[k] C') (φ : S₁_k →ₐ[k] C), (h_e_S1 C' (ψ.comp φ)).1 = New.specOver.map ψ ≫ (h_e_S1 C φ).1
  o₀ : S₁_k →ₐ[k] k
  ho₀ : (h_e_S1 k o₀).1 = 0
  B : Type
  [hB_ring : CommRing B]
  [hB_alg : Algebra k B]
  [hB_local : IsLocalRing B]
  q_B : S₁_k →ₐ[k] B
  e_lift : ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (ψ : S₁_k →ₐ[k] C),
    ((IsLocalRing.residue C).comp ψ.toRingHom = (algebraMap k (IsLocalRing.ResidueField C)).comp o₀.toRingHom) →
    ∃! ψ_B : B →ₐ[k] C, ψ_B.comp q_B = ψ
  s_B : B →ₐ[k] TrivSqZeroExt k k
  τ_B : B
  N : ℕ
  hN_eq : Nat.card (𝓞 (cmCompositum F d) ⧸ RingHom.ker ρ₀_k) ^ 2 =
    N * Nat.card (carayolT₁Submodule X wE U k x₀_k k)
  hτ_fst : (s_B τ_B).fst = 0
  hτ_snd : (s_B τ_B).snd ≠ 0
  hτ_pow : τ_B ^ N = 0
  hτ_dvd : ∀ b_el : B, (s_B b_el).fst = 0 → τ_B ∣ b_el
  hs_comp : s_B.comp q_B = (h_e_S1 (TrivSqZeroExt k k)).symm ⟨st2.y_L_pt, st2.hy_L_wE, st2.hy_L_q11⟩
  hy_L_fst : (TrivSqZeroExt.fstHom k k k).comp
    ((h_e_S1 (TrivSqZeroExt k k)).symm ⟨st2.y_L_pt, st2.hy_L_wE, st2.hy_L_q11⟩) = o₀

attribute [instance] CarayolStep5Ctx.hS₁_ring CarayolStep5Ctx.hS₁_alg CarayolStep5Ctx.hS₁_fin
  CarayolStep5Ctx.hB_ring CarayolStep5Ctx.hB_alg CarayolStep5Ctx.hB_local

namespace CarayolStep5Ctx

section
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
  {D : QuatAlg F} {τ₀ : InfinitePlace F} {𝒪 : D.QuatOrder}
  {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
  {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ} {hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w}
  {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
  {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
  {M : Over (Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r N_T hw)))}
  {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH M.left
    (M.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw)))}
  {ηn : Spec (CommRingCat.of ℂ) ⟶ M.left} {z : UpperHalfPlane}
  {wE : New.FinPlace (cmCompositum F d)} {U : CarayolLocalMatrixUnits 𝒪 (wE.below F)}
  {b : ℤ} {k : Type} [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime]
  {x₀_k : CarayolThetaObject X (Spec (CommRingCat.of k))} {ρ₀_k : 𝓞 (cmCompositum F d) →+* k}
  {τ_k : CarayolThetaObject X (Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))))}
  (ctx : CarayolStep5Ctx τ₀ X ηn z wE U b k x₀_k ρ₀_k τ_k)

def y_L_alg : ctx.S₁_k →ₐ[k] TrivSqZeroExt k k :=
  (ctx.h_e_S1 (TrivSqZeroExt k k)).symm ⟨ctx.st2.y_L_pt, ctx.st2.hy_L_wE, ctx.st2.hy_L_q11⟩
lemma hq_k_gbc : New.IsGroupBaseChange
    (New.Variety.sqZeroReduction k (Module.Dual k (Fin 2 → k))) (τ_k.pullbackMap ctx.hred_k) :=
  carayol_isGroupBaseChange_pullbackMap ctx.hred_k
def Y {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C]
    (y : New.specOver k C ⟶ x₀_k.groupScheme) :
    Over.mk (New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C))) ⟶
      τ_k.groupScheme :=
  Classical.choose (carayol_exists_point_lift ctx.hred_k y)
lemma hY {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C]
    (y : New.specOver k C ⟶ x₀_k.groupScheme) :
    New.Variety.TangentBound.toSqZeroSpec C ≫ ctx.Y y = ctx.hq_k_gbc.pointEquiv y :=
  Classical.choose_spec (carayol_exists_point_lift ctx.hred_k y)
omit [IsAlgClosed k] [Fact (ringChar k).Prime] in
private lemma isSq_fst (C : Type) [CommRing C] [Algebra k C] : New.IsSqZeroExt
    (CommRingCat.ofHom (TrivSqZeroExt.fstHom C C ((Fin 2 → k) →ₗ[k] C)).toRingHom) :=
  New.isSqZeroExt_fstHom
omit [IsAlgClosed k] [Fact (ringChar k).Prime] in
private lemma isInf_of_toSqZero {C : Type} [CommRing C] [Algebra k C]
    (Z : Over.mk (New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C))) ⟶
      τ_k.groupScheme) (hZ : New.Variety.TangentBound.toSqZeroSpec C ≫ Z = 0) :
    New.IsInfinitesimal
      (CommRingCat.ofHom (TrivSqZeroExt.fstHom C C ((Fin 2 → k) →ₗ[k] C)).toRingHom) Z := by
  rw [New.IsInfinitesimal]
  let ψ := CommRingCat.ofHom (TrivSqZeroExt.fstHom C C ((Fin 2 → k) →ₗ[k] C)).toRingHom
  let s := New.specMap (New.Variety.TangentBound.sqZeroMap (M := Fin 2 → k) (Algebra.ofId k C))
  let ι : Over.mk (Spec.map ψ ≫ (Over.mk s).hom) ⟶
      (Over.map (New.Variety.sqZeroReduction k (Module.Dual k (Fin 2 → k)))).obj
        (New.specOver k C) := Over.homMk (𝟙 _) (by
    rw [Category.id_comp]; exact (New.Variety.TangentBound.toSqZeroSpec (k := k) (M := Fin 2 → k) C).w.symm)
  have h_fac : (Over.homMk (Spec.map ψ) rfl : Over.mk (Spec.map ψ ≫ (Over.mk s).hom) ⟶ Over.mk s) =
      ι ≫ New.Variety.TangentBound.toSqZeroSpec C := Over.OverMorphism.ext (by simp [ι]; rfl)
  exact (congrArg (· ≫ Z) h_fac).trans ((Category.assoc ι _ Z).trans
    ((congrArg (ι ≫ ·) hZ).trans (AddMonObj.comp_zero ι)))

lemma hc_Y_inf {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C]
    (y : carayolT₁Submodule X wE U k x₀_k C) :
    New.IsInfinitesimal
      (CommRingCat.ofHom (TrivSqZeroExt.fstHom C C ((Fin 2 → k) →ₗ[k] C)).toRingHom)
      (ctx.c • ctx.Y y.1) :=
  isInf_of_toSqZero (ctx.c • ctx.Y y.1) <| by
    rw [New.ModuleObj.comp_smul, ctx.hY, ← map_smul, y.2.1 ctx.c ctx.hc_mem, map_zero]

lemma hc_ρ_zero {C : Type} [CommRing C] [Algebra k C] :
    Spec.preimage (New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C)))
      (ctx.st2.ρ_τ ctx.c) = 0 := by
  rw [Spec.preimage_map]
  change New.Variety.TangentBound.sqZeroMap (M := Fin 2 → k) (Algebra.ofId k C) (ctx.st2.ρ_τ ctx.c) = 0
  have hc0 : ρ₀_k ctx.c = 0 := by rw [← RingHom.mem_ker, ctx.hker_ρk]; exact ctx.hc_mem
  rw [ctx.st2.hρ_τ_eq, RingHom.comp_apply, hc0, map_zero, map_zero]

lemma hω_lift {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C]
    (y : carayolT₁Submodule X wE U k x₀_k C)
    (Z : Over.mk (New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C))) ⟶ τ_k.groupScheme)
    (hZ : New.Variety.TangentBound.toSqZeroSpec C ≫ Z = ctx.hq_k_gbc.pointEquiv y.1) :
    ctx.st2.ω₁ (ctx.c • ctx.Y y.1) = ctx.st2.ω₁ (ctx.c • Z) := by
  have := isSq_fst C (k := k)
  have h_diff := isInf_of_toSqZero (Z - ctx.Y y.1) <| by rw [AddGrpObj.comp_sub, hZ, ctx.hY, sub_self]
  have h_add := (ctx.st2.hω₁ (h_diff.smul ctx.c)).2.2.1 (ctx.hc_Y_inf y)
  have h_c_diff : ctx.st2.ω₁ (ctx.c • (Z - ctx.Y y.1)) = 0 := by
    rw [(ctx.st2.hω₁ h_diff).1 ctx.c]
    change Spec.preimage (New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C)))
      (ctx.st2.ρ_τ ctx.c) * ctx.st2.ω₁ (Z - ctx.Y y.1) = 0
    rw [ctx.hc_ρ_zero, zero_mul]
  rw [← smul_add, sub_add_cancel] at h_add; rw [h_add, h_c_diff, zero_add]

lemma h_ω₁_cY_fst {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C]
    (y : carayolT₁Submodule X wE U k x₀_k C) :
    (ctx.st2.ω₁ (ctx.c • ctx.Y y.1)).fst = 0 :=
  have := isSq_fst C (k := k); (ctx.st2.hω₁ (ctx.hc_Y_inf y)).2.2.2.1

/-- The natural deformation linear map `f(C) : T₁(C) →+ Hom_k(T_k, C)` induced by `ω₁(c • Y(y))`. -/
def f (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] :
    carayolT₁Submodule X wE U k x₀_k C →+ (Fin 2 → k) →ₗ[k] C where
  toFun y := (ctx.st2.ω₁ (ctx.c • ctx.Y y.1)).snd
  map_zero' := by
    have := isSq_fst C (k := k)
    have h1 : ctx.st2.ω₁ (ctx.c • ctx.Y (0 : New.specOver k C ⟶ x₀_k.groupScheme)) = 0 := by
      have h_inf0 := isInf_of_toSqZero (ctx.Y (0 : New.specOver k C ⟶ x₀_k.groupScheme))
        (by rw [ctx.hY, map_zero])
      have h_eq := (ctx.st2.hω₁ h_inf0).1 ctx.c
      change _ = Spec.preimage (New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C)))
        (ctx.st2.ρ_τ ctx.c) * _ at h_eq
      rw [ctx.hc_ρ_zero, zero_mul] at h_eq; exact h_eq
    refine LinearMap.ext fun l ↦ ?_
    change (ctx.st2.ω₁ (ctx.c • ctx.Y (0 : New.specOver k C ⟶ x₀_k.groupScheme))).snd l = 0
    rw [h1]; rfl
  map_add' y₁ y₂ := by
    have := isSq_fst C (k := k)
    have hy : New.Variety.TangentBound.toSqZeroSpec C ≫ (ctx.Y y₁.1 + ctx.Y y₂.1) =
        ctx.hq_k_gbc.pointEquiv (y₁.1 + y₂.1) := by rw [AddMonObj.comp_add, ctx.hY, ctx.hY, map_add]
    have h_lift := ctx.hω_lift (y₁ + y₂) (ctx.Y y₁.1 + ctx.Y y₂.1) hy
    change (ctx.st2.ω₁ (ctx.c • ctx.Y (y₁ + y₂).1)).snd = _
    rw [h_lift, smul_add, (ctx.st2.hω₁ (ctx.hc_Y_inf y₁)).2.2.1 (ctx.hc_Y_inf y₂)]; rfl

lemma h_f_smul {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C]
    (a : 𝓞 (cmCompositum F d)) (y : carayolT₁Submodule X wE U k x₀_k C) :
    ctx.f C (a • y) = ρ₀_k a • ctx.f C y := by
  have := isSq_fst C (k := k)
  have hy : New.Variety.TangentBound.toSqZeroSpec C ≫ (a • ctx.Y y.1) =
      ctx.hq_k_gbc.pointEquiv (a • y.1) := by rw [New.ModuleObj.comp_smul, ctx.hY, map_smul]
  have h_lift := ctx.hω_lift (a • y) (a • ctx.Y y.1) hy
  change (ctx.st2.ω₁ (ctx.c • ctx.Y (a • y).1)).snd = ρ₀_k a • (ctx.st2.ω₁ (ctx.c • ctx.Y y.1)).snd
  rw [h_lift, smul_comm ctx.c a, (ctx.st2.hω₁ (ctx.hc_Y_inf y)).1 a]
  have h_ρ : Spec.preimage (New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C)))
      (ctx.st2.ρ_τ a) = TrivSqZeroExt.inl (algebraMap k C (ρ₀_k a)) := by
    rw [Spec.preimage_map]
    change New.Variety.TangentBound.sqZeroMap (M := Fin 2 → k) (Algebra.ofId k C) (ctx.st2.ρ_τ a) = _
    rw [ctx.st2.hρ_τ_eq]; ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  refine LinearMap.ext fun l ↦ ?_
  change (Spec.preimage (New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C)))
    (ctx.st2.ρ_τ a) * ctx.st2.ω₁ (ctx.c • ctx.Y y.1)).snd l = _
  rw [h_ρ, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_zero, add_zero]
  simp [Algebra.smul_def]

private lemma sqZeroSpecMap_point_lift {C C' : Type} [CommRing C] [Algebra k C] [CommRing C']
    [Algebra k C'] (φ : C →ₐ[k] C') {y : New.specOver k C ⟶ x₀_k.groupScheme}
    {Z : Over.mk (New.specMap (New.Variety.TangentBound.sqZeroMap (Algebra.ofId k C))) ⟶ τ_k.groupScheme}
    (hZ : New.Variety.TangentBound.toSqZeroSpec C ≫ Z = ctx.hq_k_gbc.pointEquiv y) :
    New.Variety.TangentBound.toSqZeroSpec C' ≫ New.Variety.TangentBound.sqZeroSpecMap (M := Fin 2 → k) φ ≫ Z =
      ctx.hq_k_gbc.pointEquiv (New.specOver.map φ ≫ y) := by
  apply Over.OverMorphism.ext; have h1 := congrArg CommaMorphism.left hZ
  have h_red : (New.Variety.TangentBound.toSqZeroSpec (k := k) (M := Fin 2 → k) C').left ≫
      (New.Variety.TangentBound.sqZeroSpecMap (M := Fin 2 → k) φ).left =
      (New.specOver.map φ).left ≫ (New.Variety.TangentBound.toSqZeroSpec (k := k) (M := Fin 2 → k) C).left := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext x; simp
  simp only [Over.comp_left, New.IsGroupBaseChange.pointEquiv_apply, Functor.map_comp] at h1 ⊢
  rw [← Category.assoc _ _ Z.left, h_red, Category.assoc, h1, ← Category.assoc]; rfl

lemma h_f_nat {C C' : Type} [CommRing C] [Algebra k C] [IsLocalRing C]
    [CommRing C'] [Algebra k C'] [IsLocalRing C']
    (ψ : C →ₐ[k] C') (y : carayolT₁Submodule X wE U k x₀_k C) (l : Fin 2 → k) :
    ctx.f C' ⟨New.specOver.map ψ ≫ y.1, carayolT₁Submodule_precomp ψ y⟩ l = ψ (ctx.f C y l) := by
  have := isSq_fst C (k := k)
  let gC := New.Variety.TangentBound.sqZeroSpecMap (M := Fin 2 → k) ψ
  have hgC : gC.left = Spec.map (CommRingCat.ofHom (New.Variety.TangentBound.sqZeroMap ψ)) := rfl
  have h_lift_g : New.Variety.TangentBound.toSqZeroSpec C' ≫ gC ≫ ctx.Y y.1 =
      ctx.hq_k_gbc.pointEquiv (New.specOver.map ψ ≫ y.1) :=
    ctx.sqZeroSpecMap_point_lift ψ (ctx.hY y.1)
  have h_eq := ctx.hω_lift ⟨New.specOver.map ψ ≫ y.1, carayolT₁Submodule_precomp ψ y⟩
    (gC ≫ ctx.Y y.1) h_lift_g
  change (ctx.st2.ω₁ (ctx.c • ctx.Y _)).snd l = ψ ((ctx.st2.ω₁ (ctx.c • ctx.Y y.1)).snd l)
  rw [h_eq, ← New.ModuleObj.comp_smul, (ctx.st2.hω₁ (ctx.hc_Y_inf y)).2.2.2.2 gC hgC]
  simp [New.Variety.TangentBound.sqZeroMap]

def f₀ : carayolT₁Submodule X wE U k x₀_k k →ₛₗ[ρ₀_k] (Fin 2 → k) →ₗ[k] k where
  toFun := ctx.f k; map_add' := (ctx.f k).map_add; map_smul' a y := ctx.h_f_smul a y
def y_B : carayolT₁Submodule X wE U k x₀_k ctx.B := ctx.h_e_S1 ctx.B ctx.q_B
def fu : (Fin 2 → k) →ₗ[k] ctx.B := ctx.f ctx.B ctx.y_B

theorem hfu_tan (l : Fin 2 → k) : (ctx.s_B (ctx.fu l)).snd = 0 := by
  let y_s := ctx.h_e_S1 (TrivSqZeroExt k k) (ctx.s_B.comp ctx.q_B)
  have h_nat_s : ctx.f (TrivSqZeroExt k k) y_s l = ctx.s_B (ctx.fu l) := by
    have h1 : y_s = ⟨New.specOver.map ctx.s_B ≫ ctx.y_B.1,
        carayolT₁Submodule_precomp ctx.s_B ctx.y_B⟩ := Subtype.ext (ctx.e_S1_nat ctx.s_B ctx.q_B)
    rw [h1]; exact ctx.h_f_nat ctx.s_B ctx.y_B l
  rw [← h_nat_s]
  let π_s : TrivSqZeroExt k k →ₐ[k] TrivSqZeroExt k k :=
    (Algebra.ofId k (TrivSqZeroExt k k)).comp (TrivSqZeroExt.fstHom k k k)
  let Z' := ctx.Y y_s.1 - New.Variety.TangentBound.sqZeroSpecMap π_s ≫ ctx.Y y_s.1
  have hZ' : New.Variety.TangentBound.toSqZeroSpec (TrivSqZeroExt k k) ≫ Z' =
      ctx.hq_k_gbc.pointEquiv y_s.1 := by
    rw [AddGrpObj.comp_sub, ctx.hY]
    have h1 := ctx.sqZeroSpecMap_point_lift π_s (ctx.hY y_s.1)
    have h_spec : New.specOver.map π_s ≫ y_s.1 = 0 := by
      rw [← ctx.e_S1_nat π_s (ctx.s_B.comp ctx.q_B)]
      have h_eq : π_s.comp (ctx.s_B.comp ctx.q_B) = (Algebra.ofId k (TrivSqZeroExt k k)).comp ctx.o₀ := by
        rw [← AlgHom.comp_assoc, show π_s.comp ctx.s_B = (Algebra.ofId k (TrivSqZeroExt k k)).comp
          ((TrivSqZeroExt.fstHom k k k).comp ctx.s_B) from rfl, AlgHom.comp_assoc (Algebra.ofId _ _),
          AlgHom.comp_assoc (TrivSqZeroExt.fstHom k k k), ctx.hs_comp, ctx.hy_L_fst]
      rw [h_eq, ctx.e_S1_nat (Algebra.ofId k (TrivSqZeroExt k k)) ctx.o₀, ctx.ho₀, AddMonObj.comp_zero]
    rw [h1, h_spec, map_zero, sub_zero]
  let fst_M := New.Variety.TangentBound.sqZeroMap (M := Fin 2 → k) (TrivSqZeroExt.fstHom k k k)
  have h_isSq_fst : New.IsSqZeroExt (CommRingCat.ofHom fst_M) :=
    ⟨fun a ↦ ⟨New.Variety.TangentBound.sqZeroMap (Algebra.ofId k (TrivSqZeroExt k k)) a, by
      ext <;> simp [fst_M, New.Variety.TangentBound.sqZeroMap, TrivSqZeroExt.algebraMap_eq_inl]⟩,
      fun {a b} ha hb ↦ by
        have ha' : fst_M a = 0 := ha; have hb' : fst_M b = 0 := hb
        have ha0 : (TrivSqZeroExt.fst a).fst = 0 := by simpa [fst_M] using congrArg TrivSqZeroExt.fst ha'
        have hb0 : (TrivSqZeroExt.fst b).fst = 0 := by simpa [fst_M] using congrArg TrivSqZeroExt.fst hb'
        have has : ∀ m, ((TrivSqZeroExt.snd a) m).fst = 0 := fun m ↦ by
          simpa [fst_M] using congrArg (fun x : TrivSqZeroExt k ((Fin 2 → k) →ₗ[k] k) ↦ TrivSqZeroExt.snd x m) ha'
        have hbs : ∀ m, ((TrivSqZeroExt.snd b) m).fst = 0 := fun m ↦ by
          simpa [fst_M] using congrArg (fun x : TrivSqZeroExt k ((Fin 2 → k) →ₗ[k] k) ↦ TrivSqZeroExt.snd x m) hb'
        ext <;> simp [ha0, hb0, has, hbs]⟩
  have hZ'_inf : New.IsInfinitesimal (CommRingCat.ofHom fst_M) Z' := by
    have h_red_eq : Spec.map (CommRingCat.ofHom fst_M) ≫
        (New.Variety.TangentBound.sqZeroSpecMap (M := Fin 2 → k) π_s).left =
        Spec.map (CommRingCat.ofHom fst_M) := by
      change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2; ext <;> simp [π_s, fst_M, New.Variety.TangentBound.sqZeroMap, TrivSqZeroExt.algebraMap_eq_inl]
    rw [New.IsInfinitesimal, AddGrpObj.comp_sub, sub_eq_zero]; apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom fst_M) ≫ (ctx.Y y_s.1).left =
      Spec.map (CommRingCat.ofHom fst_M) ≫
        ((New.Variety.TangentBound.sqZeroSpecMap (M := Fin 2 → k) π_s).left ≫ (ctx.Y y_s.1).left)
    rw [← Category.assoc, h_red_eq]
  have h_zero_ω : ctx.st2.ω₁ (ctx.c • Z') = 0 := by
    rw [(ctx.st2.hω₁ hZ'_inf).1 ctx.c]
    change Spec.preimage (New.specMap (New.Variety.TangentBound.sqZeroMap
      (Algebra.ofId k (TrivSqZeroExt k k)))) (ctx.st2.ρ_τ ctx.c) * ctx.st2.ω₁ Z' = 0
    rw [ctx.hc_ρ_zero, zero_mul]
  have h_eq := ctx.hω_lift y_s Z' hZ'; change ((ctx.st2.ω₁ (ctx.c • ctx.Y y_s.1)).snd l).snd = 0
  rw [h_eq, h_zero_ω]; rfl

end
end CarayolStep5Ctx
end Lib.HilbertGalois.Carayol
