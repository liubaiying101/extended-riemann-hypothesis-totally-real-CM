module

public import Lib.HilbertGalois.Carayol.CarayolComplexBFibre
public import Lib.HilbertGalois.Carayol.CarayolTangentTorsionAlg
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Carayol Morita Local-Equation Lie Line & Tangent Detection

1. `CarayolMoritaIsLieLine` & `CarayolMoritaIsLieLine.exists_detects_tangent`: rank-1 Morita
   tangent line and tangent-detecting coordinate `T : S` at every `k`-point `o : S →ₐ[V] k`.
2. `carayol_morita_exists_isLieLine`: constructs `CarayolMoritaIsLieLine` from the `k`-Lie chart
   and rank-1 projector data (`mD_k q₁₁ * mE_k (star β - b) = X₁₀ ⬝ ξ₁₀ᵀ`).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory TrivSqZeroExt
open scoped NumberField Matrix DualNumber

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section MoritaLieLine

/-- Rank-1 Morita tangent line `L : k →+ A(k[ε])` over `V` on which `𝓞 E` acts through `ρ`,
`U.q₁₁` acts trivially, and `v ↦ ((star β - b) • v) ≫ q₁₁` maps all tangent vectors into `L`. -/
structure CarayolMoritaIsLieLine {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {V k : Type} [CommRing V] [Field k] [Algebra V k]
    {A : Over (Spec (CommRingCat.of V))} [New.AddObj A]
    [New.ModuleObj (𝓞 (cmCompositum F d)) A]
    (quatAct : 𝒪.carrier → (A ⟶ A)) (q₁₁ : 𝒪.carrier)
    (ρ : 𝓞 (cmCompositum F d) →+* k) (b : ℤ)
    (L : k →+ (New.specOver V (TrivSqZeroExt k k) ⟶ A)) : Prop where
  apply_one_ne_zero : L 1 ≠ 0
  fstHom_comp (m : k) : New.specOver.map (TrivSqZeroExt.fstHom V k k) ≫ L m = 0
  smul_apply (a : 𝓞 (cmCompositum F d)) (m : k) : a • L m = L (ρ a * m)
  quat_q11_apply (m : k) : L m ≫ quatAct q₁₁ = L m
  scale_comp (m : k) :
    New.specOver.map ((TrivSqZeroExt.map (m • LinearMap.id)).restrictScalars V) ≫ L 1 = L m
  exists_smul_quat_eq : ∀ v : New.specOver V (TrivSqZeroExt k k) ⟶ A,
    New.specOver.map (TrivSqZeroExt.fstHom V k k) ≫ v = 0 →
    ∃ m : k, ((star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) • v) ≫ quatAct q₁₁ = L m

omit [NumberField.IsTotallyReal F] in
/-- Tangent detection at every `k`-point `o : S →ₐ[V] k` of a Morita direct-summand subgroup scheme
`ι : Spec S ↪ A` cut out by `d₀`, `I ≤ ker ρ`, and `q₁₁`. -/
lemma CarayolMoritaIsLieLine.exists_detects_tangent {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {V k : Type} [CommRing V] [Field k] [Algebra V k]
    {A : Over (Spec (CommRingCat.of V))} [New.AddObj A]
    [New.ModuleObj (𝓞 (cmCompositum F d)) A]
    {quatAct : 𝒪.carrier → (A ⟶ A)} {q₁₁ : 𝒪.carrier}
    (hquat_lin : New.IsLinear (R := 𝓞 (cmCompositum F d)) (quatAct q₁₁))
    {ρ : 𝓞 (cmCompositum F d) →+* k} {b : ℤ}
    {L : k →+ (New.specOver V (TrivSqZeroExt k k) ⟶ A)}
    (hL : CarayolMoritaIsLieLine quatAct q₁₁ ρ b L)
    {d₀ : 𝓞 (cmCompositum F d)} (hd₀ : ρ d₀ = 0)
    (hcop : IsCoprime d₀ (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    {I : Ideal (𝓞 F)} (hI : ∀ a ∈ I, ρ (algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a) = 0)
    {S : Type} [CommRing S] [Algebra V S]
    (ι : New.specOver V S ⟶ A) [Mono ι.left]
    (h_ker_d : d₀ • ι = 0) (h_ker_I : ∀ a ∈ I, algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a • ι = 0)
    (h_ker_q : ι ≫ quatAct q₁₁ = ι)
    (h_lift : ∀ ⦃W : Over (Spec (CommRingCat.of V))⦄ (w : W ⟶ A),
      d₀ • w = 0 → (∀ a ∈ I, algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a • w = 0) →
      w ≫ quatAct q₁₁ = w → ∃ u : W ⟶ New.specOver V S, u ≫ ι = w)
    (o : S →ₐ[V] k) :
    ∃ T : S, ∀ v : S →ₐ[V] TrivSqZeroExt k k,
      (∀ a : S, (v a).fst = o a) → (v T).snd = 0 → ∀ a : S, (v a).snd = 0 := by
  have _ : IsAddMonHom (quatAct q₁₁) := hquat_lin.toIsAddMonHom
  obtain ⟨r, c, hc⟩ := hcop
  have h_tors_d (W : Over (Spec (CommRingCat.of V))) (w : W ⟶ New.specOver V S) : d₀ • (w ≫ ι) = 0 := by rw [← New.ModuleObj.comp_smul, h_ker_d, AddMonObj.comp_zero]
  have h_tors_I (W : Over (Spec (CommRingCat.of V))) (w : W ⟶ New.specOver V S) (a : 𝓞 F) (ha : a ∈ I) :
      algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a • (w ≫ ι) = 0 := by rw [← New.ModuleObj.comp_smul, h_ker_I a ha, AddMonObj.comp_zero]
  have h_tors_q (W : Over (Spec (CommRingCat.of V))) (w : W ⟶ New.specOver V S) : (w ≫ ι) ≫ quatAct q₁₁ = w ≫ ι := by rw [Category.assoc, h_ker_q]
  let p : New.specOver V (TrivSqZeroExt k k) ⟶ A := New.specOver.map ((inlAlgHom V k k).comp o) ≫ ι
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : S →ₐ[V] TrivSqZeroExt k k, New.specOver.map v₀ ≫ ι = L 1 + p :=
    New.specOver.map_bijective.surjective.exists.mp <|
      h_lift (L 1 + p)
        (by rw [smul_add, hL.smul_apply, hd₀, zero_mul, map_zero, zero_add]; exact h_tors_d _ _)
        (fun a ha ↦ by rw [smul_add, hL.smul_apply, hI a ha, zero_mul, map_zero, zero_add]; exact h_tors_I _ _ a ha)
        (by rw [AddMonObj.add_comp, hL.quat_q11_apply, h_tors_q])
  obtain ⟨T, hT⟩ : ∃ T : S, (v₀ T).snd = 0 → ∀ a : S, (v₀ a).snd = 0 := forall_imp_iff_exists_imp.mp id
  refine ⟨T, fun v hv hvT a ↦ ?_⟩
  have _ : Mono ι := Over.mono_of_mono_left ι
  let w : New.specOver V (TrivSqZeroExt k k) ⟶ A := New.specOver.map v ≫ ι - p
  have hw_q : w ≫ quatAct q₁₁ = w := by dsimp only [w]; rw [AddGrpObj.sub_comp, h_tors_q, h_tors_q]
  have hw_d : d₀ • w = 0 := by dsimp only [w]; rw [smul_sub, h_tors_d, h_tors_d, sub_self]
  have h_tan : New.specOver.map (TrivSqZeroExt.fstHom V k k) ≫ (c • w) = 0 := by
    rw [New.ModuleObj.comp_smul]
    have h0 : New.specOver.map (TrivSqZeroExt.fstHom V k k) ≫ w = 0 := by
      dsimp only [w, p]
      rw [AddGrpObj.comp_sub, ← Category.assoc, ← Category.assoc, New.specOver.map_comp, New.specOver.map_comp,
        sub_eq_zero]
      congr 2; ext x; exact hv x
    rw [h0, smul_zero]
  obtain ⟨m, hm⟩ := hL.exists_smul_quat_eq (c • w) h_tan
  have h_lhs : ((star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) • (c • w)) ≫ quatAct q₁₁ = w := by
    rw [hquat_lin.smul_comp, hquat_lin.smul_comp, hw_q, smul_smul, mul_comm, eq_sub_of_add_eq' hc,
      sub_smul, one_smul, mul_smul, hw_d, smul_zero, sub_zero]
  rw [h_lhs, ← hL.scale_comp m] at hm
  have h_scale_p : New.specOver.map ((TrivSqZeroExt.map (m • LinearMap.id)).restrictScalars V) ≫ p = p := by
    dsimp only [p]; rw [← Category.assoc, New.specOver.map_comp]; congr 2; ext x <;> simp [TrivSqZeroExt.inlAlgHom_apply]
  have h_v_eq : New.specOver.map (((TrivSqZeroExt.map (m • LinearMap.id)).restrictScalars V).comp v₀) ≫ ι = New.specOver.map v ≫ ι := by
    rw [← New.specOver.map_comp, Category.assoc, hv₀, AddMonObj.comp_add, ← hm, h_scale_p]; dsimp only [w]; abel
  have hv_alg : v = ((TrivSqZeroExt.map (m • LinearMap.id)).restrictScalars V).comp v₀ :=
    New.specOver.map_bijective.injective ((cancel_mono ι).mp h_v_eq.symm)
  have h_snd (x : S) : (v x).snd = m * (v₀ x).snd := by simpa [smul_eq_mul] using congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hv_alg x)
  rw [h_snd T, mul_eq_zero] at hvT; rw [h_snd a, mul_eq_zero]; exact hvT.imp_right fun h ↦ hT h a

/-- Constructs `CarayolMoritaIsLieLine` on `y.groupScheme` over `V` from the `k`-Lie chart and
rank-1 Morita matrix factorization at the reduction `x₀ = New.specMap (algebraMap V k) ≫ y`. -/
theorem carayol_morita_exists_isLieLine {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {V k : Type} [CommRing V] [Field k] [Algebra V k]
    {y : CarayolThetaObject X (Spec (CommRingCat.of V))}
    {x₀ : CarayolThetaObject X (Spec (CommRingCat.of k))}
    (hx : New.specMap (algebraMap V k) ≫ y = x₀)
    {q₁₁ : 𝒪.carrier} {ρ₀_k : 𝓞 (cmCompositum F d) →+* k} {b : ℤ}
    {V_k : x₀.groupScheme.left.Opens}
    {z_k : Fin (carayolAbelianDim F) → Γ(x₀.groupScheme.left, V_k)}
    {mE_k : 𝓞 (cmCompositum F d) → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) k}
    {mD_k : 𝒪.carrier → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) k}
    (hlie_k : New.IsLieChart x₀.groupScheme (𝟙 (Spec (CommRingCat.of k))) V_k z_k mE_k)
    (hmD_k_act : ∀ ⦃C : CommRingCat⦄ ⦃φ : CommRingCat.of k ⟶ C⦄ ⦃t : Spec C ⟶ Spec (CommRingCat.of k)⦄,
      Spec.map φ ≫ 𝟙 _ = t → ∀ ⦃C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [New.IsSqZeroExt ψ]
        ⦃v : Over.mk t ⟶ x₀.groupScheme⦄, New.IsInfinitesimal ψ v → ∀ q : 𝒪.carrier,
        New.tangentCoords z_k (v ≫ x₀.quatAct q) = (mD_k q).map φ *ᵥ New.tangentCoords z_k v)
    {X₁₀ ξ₁₀ : Fin (carayolAbelianDim F) → k} {k₁ : Fin (carayolAbelianDim F)}
    (hX₁₀_unit : IsUnit (X₁₀ k₁))
    (h_mat_red : mD_k q₁₁ * mE_k (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) =
      Matrix.vecMulVec X₁₀ ξ₁₀)
    (heig₁_k : ∀ a : 𝓞 (cmCompositum F d), mE_k a *ᵥ X₁₀ = ρ₀_k a • X₁₀)
    (hmD_q11_X₁₀ : mD_k q₁₁ *ᵥ X₁₀ = X₁₀) :
    ∃ L : k →+ (New.specOver V (TrivSqZeroExt k k) ⟶ y.groupScheme),
      CarayolMoritaIsLieLine y.quatAct q₁₁ ρ₀_k b L := by
  let _ := ‹NumberField.IsTotallyReal F›; let hq_Vk := carayol_isGroupBaseChange_pullbackMap hx
  have h_ht : Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ≫ 𝟙 (Spec (CommRingCat.of k)) = New.specMap (algebraMap k (DualNumber k)) := Category.comp_id _
  have h_in : New.LandsIn (0 : Over.mk (New.specMap (algebraMap k (DualNumber k))) ⟶ x₀.groupScheme).left V_k := (hlie_k.2 h_ht).1
  have h_fst_sq : New.IsSqZeroExt (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) := New.isSqZeroExt_fstHom
  have h_ex (m : k) : ∃! v : New.specOver k (DualNumber k) ⟶ x₀.groupScheme,
      New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) v ∧
      New.tangentCoords z_k v = fun j ↦ DualNumber.eps * algebraMap k (DualNumber k) (m * X₁₀ j) :=
    hlie_k.isEtaleChart.existsUnique_tangentCoords_eq h_in h_fst_sq _ fun j ↦ by simp
  let L_k : k → (New.specOver k (DualNumber k) ⟶ x₀.groupScheme) := fun m ↦ (h_ex m).choose
  have hLk_inf (m : k) : New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) (L_k m) := (h_ex m).choose_spec.1.1
  have hLk_tc (m : k) : New.tangentCoords z_k (L_k m) = fun j ↦ DualNumber.eps * algebraMap k (DualNumber k) (m * X₁₀ j) := (h_ex m).choose_spec.1.2
  have h_dual_mv (M : Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) k) (v : Fin (carayolAbelianDim F) → k) :
      M.map (algebraMap k (DualNumber k)) *ᵥ (fun i ↦ DualNumber.eps * algebraMap k (DualNumber k) (v i)) =
        fun j ↦ DualNumber.eps * algebraMap k (DualNumber k) ((M *ᵥ v) j) := by
    ext1 j; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_left_comm, ← map_mul]
  have hLk_eq_of {v : New.specOver k (DualNumber k) ⟶ x₀.groupScheme} {m : k}
      (hv : New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) v)
      (htc : New.tangentCoords z_k v = fun j ↦ DualNumber.eps * algebraMap k (DualNumber k) (m * X₁₀ j)) : v = L_k m := (h_ex m).choose_spec.2 v ⟨hv, htc⟩
  have hLk_zero : L_k 0 = 0 := (hLk_eq_of (by rw [New.IsInfinitesimal, AddMonObj.comp_zero]) (by
    have h0 : New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)
        (0 : New.specOver k (DualNumber k) ⟶ x₀.groupScheme) := by rw [New.IsInfinitesimal, AddMonObj.comp_zero]
    have h := hlie_k.tangentCoords_add h_ht h0 h0; rw [add_zero] at h; ext1 j; simp [left_eq_add.mp h])).symm
  have hLk_add (m₁ m₂ : k) : L_k (m₁ + m₂) = L_k m₁ + L_k m₂ := (hLk_eq_of
    (by rw [New.IsInfinitesimal, AddMonObj.comp_add, hLk_inf, hLk_inf, add_zero])
    (by rw [hlie_k.tangentCoords_add h_ht (hLk_inf m₁) (hLk_inf m₂), hLk_tc, hLk_tc]; ext1 j; simp only [Pi.add_apply, add_mul, map_add, mul_add])).symm
  let toV (v : New.specOver k (DualNumber k) ⟶ x₀.groupScheme) : New.specOver V (DualNumber k) ⟶ y.groupScheme := carayolIdVkInv ≫ hq_Vk.pointEquiv v
  have htoV_inj : Function.Injective toV := fun v₁ v₂ h ↦ hq_Vk.pointEquiv.injective <| by
    have hid : carayolIdVk (V := V) (k := k) (C := DualNumber k) ≫ carayolIdVkInv (V := V) (k := k) (C := DualNumber k) = 𝟙 _ := Over.OverMorphism.ext (Category.id_comp _)
    simpa [toV, ← Category.assoc, hid] using congrArg (carayolIdVk (V := V) (k := k) (C := DualNumber k) ≫ ·) h
  have htoV_quat (v : New.specOver k (DualNumber k) ⟶ x₀.groupScheme) (q : 𝒪.carrier) :
      toV (v ≫ x₀.quatAct q) = toV v ≫ y.quatAct q := by
    dsimp only [toV]; rw [Category.assoc]; congr 1
    apply y.isGroupBaseChange.pointEquiv.injective; apply Over.OverMorphism.ext
    have hq_y : (y.quatAct q).left ≫ y.toFamily.left = y.toFamily.left ≫ (X.quatAct q).left := by
      simpa [New.IsGroupBaseChange.pointEquiv_apply] using congrArg CommaMorphism.left (y.pointEquiv_quatAct q (𝟙 _))
    have hq_x : (x₀.quatAct q).left ≫ x₀.toFamily.left = x₀.toFamily.left ≫ (X.quatAct q).left := by
      simpa [New.IsGroupBaseChange.pointEquiv_apply] using congrArg CommaMorphism.left (x₀.pointEquiv_quatAct q (𝟙 _))
    have h_fam : (y.pullbackMap hx).left ≫ y.toFamily.left = x₀.toFamily.left := y.isGroupBaseChange.isPullback.lift_fst _ _ _
    change ((v ≫ x₀.quatAct q).left ≫ (y.pullbackMap hx).left) ≫ y.toFamily.left = ((v.left ≫ (y.pullbackMap hx).left) ≫ (y.quatAct q).left) ≫ y.toFamily.left
    rw [Category.assoc, Category.assoc, h_fam, Over.comp_left, Category.assoc, hq_x, hq_y,
      Category.assoc v.left, ← Category.assoc (y.pullbackMap hx).left, h_fam]
  let L : k →+ (New.specOver V (DualNumber k) ⟶ y.groupScheme) :=
    { toFun := fun m ↦ toV (L_k m), map_zero' := by simp [toV, hLk_zero], map_add' := fun m₁ m₂ ↦ by simp [toV, hLk_add, AddMonObj.comp_add] }
  refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hLk1 : L_k 1 = 0 := htoV_inj (by simpa [L, toV] using h0)
    have h1 := congrArg (fun f ↦ TrivSqZeroExt.snd (f k₁)) ((hLk_tc 1).symm.trans (by rw [hLk1, ← hLk_zero, hLk_tc 0]))
    dsimp only at h1
    rw [mul_comm DualNumber.eps, mul_comm DualNumber.eps, DualNumber.eps, TrivSqZeroExt.algebraMap_eq_inl,
      TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_inr,
      smul_eq_mul, smul_eq_mul, one_mul, zero_mul, mul_one, mul_one] at h1
    exact hX₁₀_unit.ne_zero h1
  · intro m
    let fst_mor : New.specOver k k ⟶ New.specOver k (DualNumber k) :=
      Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) (by
        change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2)
    have hcomp : New.specOver.map (TrivSqZeroExt.fstHom V k k) ≫ carayolIdVkInv = carayolIdVkInv ≫ (Over.map (New.specMap (algebraMap V k))).map fst_mor :=
      Over.OverMorphism.ext (by simp [New.specOver.map, carayolIdVkInv, fst_mor]; rfl)
    have hfst_L : fst_mor ≫ L_k m = 0 := by
      have h := hLk_inf m; rw [New.IsInfinitesimal] at h
      let fst_inf : Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ (New.specOver k (DualNumber k)).hom) ⟶ New.specOver k (DualNumber k) :=
        Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) rfl
      let fst_iso : New.specOver k k ⟶ Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ (New.specOver k (DualNumber k)).hom) :=
        Over.homMk (𝟙 _) (by rw [Category.id_comp]; exact fst_mor.w)
      rw [show fst_mor = fst_iso ≫ fst_inf from Over.OverMorphism.ext (Category.id_comp _).symm, Category.assoc, h, AddMonObj.comp_zero]
    change New.specOver.map (TrivSqZeroExt.fstHom V k k) ≫ carayolIdVkInv ≫ hq_Vk.pointEquiv (L_k m) = 0
    rw [← Category.assoc, hcomp, Category.assoc]
    have hpe : (Over.map (New.specMap (algebraMap V k))).map fst_mor ≫ hq_Vk.pointEquiv (L_k m) = hq_Vk.pointEquiv (fst_mor ≫ L_k m) :=
      Over.OverMorphism.ext (by simp [New.IsGroupBaseChange.pointEquiv_apply])
    rw [hpe, hfst_L, map_zero, AddMonObj.comp_zero]
  · intro a m; change a • toV (L_k m) = toV (L_k (ρ₀_k a * m))
    rw [show a • toV (L_k m) = toV (a • L_k m) from by simp [toV, New.ModuleObj.comp_smul]]; refine congrArg toV (hLk_eq_of ((hLk_inf m).smul a) ?_)
    rw [((hlie_k.2 h_ht).2 (hLk_inf m)).1 a, hLk_tc m, show ⇑(ConcreteCategory.hom (CommRingCat.ofHom (algebraMap k (DualNumber k)))) = algebraMap k (DualNumber k) from rfl,
      h_dual_mv, show (fun j ↦ m * X₁₀ j) = m • X₁₀ from rfl, Matrix.mulVec_smul, heig₁_k a]
    ext1 j; simp only [Pi.smul_apply, smul_eq_mul, mul_comm m, mul_assoc]
  · intro m; change toV (L_k m) ≫ y.quatAct q₁₁ = toV (L_k m)
    rw [← htoV_quat]; refine congrArg toV (hLk_eq_of ?_ ?_)
    · have _ := x₀.quatAct_isLinear q₁₁; rw [New.IsInfinitesimal, ← Category.assoc, hLk_inf m, AddMonObj.zero_comp]
    · rw [hmD_k_act h_ht (hLk_inf m) q₁₁, hLk_tc m,
        show ⇑(ConcreteCategory.hom (CommRingCat.ofHom (algebraMap k (DualNumber k)))) = algebraMap k (DualNumber k) from rfl,
        h_dual_mv, show (fun j ↦ m * X₁₀ j) = m • X₁₀ from rfl, Matrix.mulVec_smul, hmD_q11_X₁₀]; rfl
  · intro m
    let σ_k : DualNumber k →ₐ[k] DualNumber k := TrivSqZeroExt.map (m • LinearMap.id)
    have hcomp : New.specOver.map (σ_k.restrictScalars V) ≫ carayolIdVkInv =
        carayolIdVkInv ≫ (Over.map (New.specMap (algebraMap V k))).map (New.specOver.map σ_k) :=
      Over.OverMorphism.ext (by simp [New.specOver.map, carayolIdVkInv, σ_k])
    change New.specOver.map (σ_k.restrictScalars V) ≫ carayolIdVkInv ≫ hq_Vk.pointEquiv (L_k 1) = toV (L_k m)
    rw [← Category.assoc, hcomp, Category.assoc]
    have hpe : (Over.map (New.specMap (algebraMap V k))).map (New.specOver.map σ_k) ≫ hq_Vk.pointEquiv (L_k 1) =
        hq_Vk.pointEquiv (New.specOver.map σ_k ≫ L_k 1) :=
      Over.OverMorphism.ext (by simp [New.IsGroupBaseChange.pointEquiv_apply])
    rw [hpe]; refine congrArg toV (hLk_eq_of ?_ ?_)
    · let fst_inf : Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫
          (New.specOver k (DualNumber k)).hom) ⟶ New.specOver k (DualNumber k) :=
        Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) rfl
      have hfst : fst_inf ≫ New.specOver.map σ_k = fst_inf := Over.OverMorphism.ext (by
        change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2
        ext x; simp [σ_k.commutes]; change (σ_k (TrivSqZeroExt.inr 1)).fst = 0; rw [TrivSqZeroExt.map_inr, TrivSqZeroExt.fst_inr])
      rw [New.IsInfinitesimal, ← Category.assoc]; change (fst_inf ≫ New.specOver.map σ_k) ≫ L_k 1 = 0
      rw [hfst]; exact hLk_inf 1
    · rw [New.IsEtaleChart.tangentCoords_comp h_in (hLk_inf 1) (New.specOver.map σ_k) rfl, hLk_tc 1]
      have hσ_eps : σ_k DualNumber.eps = DualNumber.eps * algebraMap k (DualNumber k) m := by
        apply TrivSqZeroExt.ext
        · rw [DualNumber.eps, TrivSqZeroExt.map_inr, TrivSqZeroExt.fst_inr, mul_comm, TrivSqZeroExt.algebraMap_eq_inl,
            TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.fst_inr]
        · rw [mul_comm, DualNumber.eps, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.inl_mul_inr,
            TrivSqZeroExt.snd_inr, TrivSqZeroExt.map_inr, TrivSqZeroExt.snd_inr, smul_eq_mul]; simp [smul_eq_mul]
      ext1 j; change σ_k (DualNumber.eps * algebraMap k (DualNumber k) (1 * X₁₀ j)) = _
      rw [map_mul, σ_k.commutes, hσ_eps, one_mul, mul_assoc, ← map_mul]
  · intro v hv
    let v_k : New.specOver k (DualNumber k) ⟶ x₀.groupScheme := hq_Vk.pointEquiv.symm (carayolIdVk ≫ v)
    have hv_eq : toV v_k = v := by
      dsimp only [toV, v_k]; rw [hq_Vk.pointEquiv.apply_symm_apply, ← Category.assoc]
      have hid : carayolIdVkInv (V := V) (k := k) (C := DualNumber k) ≫ carayolIdVk = 𝟙 _ := Over.OverMorphism.ext (Category.id_comp _)
      rw [hid, Category.id_comp]
    have hvk_inf : New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) v_k := by
      let fst_mor : New.specOver k k ⟶ New.specOver k (DualNumber k) :=
        Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) (by
          change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2)
      have h1 := congrArg (carayolIdVk (V := V) (k := k) (C := k) ≫ ·) hv; rw [AddMonObj.comp_zero, ← Category.assoc] at h1
      have hcomm : carayolIdVk (V := V) (k := k) (C := k) ≫ New.specOver.map (TrivSqZeroExt.fstHom V k k) =
          (Over.map (New.specMap (algebraMap V k))).map fst_mor ≫ carayolIdVk :=
        Over.OverMorphism.ext (by simp [New.specOver.map, carayolIdVk, fst_mor]; rfl)
      have h_fst_vk : fst_mor ≫ v_k = 0 := hq_Vk.pointEquiv.injective <| by
        have hpe : hq_Vk.pointEquiv (fst_mor ≫ v_k) = (Over.map (New.specMap (algebraMap V k))).map fst_mor ≫ hq_Vk.pointEquiv v_k :=
          Over.OverMorphism.ext (by simp [New.IsGroupBaseChange.pointEquiv_apply])
        rw [map_zero, hpe, show hq_Vk.pointEquiv v_k = carayolIdVk ≫ v from hq_Vk.pointEquiv.apply_symm_apply _, ← Category.assoc, ← hcomm, h1]
      let fst_inf : Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ (New.specOver k (DualNumber k)).hom) ⟶ New.specOver k (DualNumber k) :=
        Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) rfl
      let fst_iso : Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ (New.specOver k (DualNumber k)).hom) ⟶ New.specOver k k :=
        Over.homMk (𝟙 _) (by rw [Category.id_comp]; exact fst_mor.w.symm)
      rw [New.IsInfinitesimal]; change fst_inf ≫ v_k = 0
      rw [show fst_inf = fst_iso ≫ fst_mor from Over.OverMorphism.ext (Category.id_comp _).symm, Category.assoc, h_fst_vk, AddMonObj.comp_zero]
    let tc := New.tangentCoords z_k v_k
    have htc_fst (j : Fin (carayolAbelianDim F)) : (tc j).fst = 0 := New.IsEtaleChart.map_tangentCoords_eq_zero h_in hvk_inf j
    have htc_eq (j : Fin (carayolAbelianDim F)) : tc j = DualNumber.eps * algebraMap k (DualNumber k) (tc j).snd := TrivSqZeroExt.ext
      (by rw [htc_fst j, mul_comm, DualNumber.eps, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.fst_inr])
      (by rw [mul_comm, DualNumber.eps, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.snd_inr, smul_eq_mul, mul_one])
    let m : k := ∑ j, ξ₁₀ j * (tc j).snd; refine ⟨m, ?_⟩
    rw [← hv_eq, ← show toV ((star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) • v_k) =
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) • toV v_k from by simp [toV, New.ModuleObj.comp_smul], ← htoV_quat]
    refine congrArg toV (hLk_eq_of ?_ ?_)
    · have _ := x₀.quatAct_isLinear q₁₁; rw [New.IsInfinitesimal, ← Category.assoc, (hvk_inf.smul _), AddMonObj.zero_comp]
    · rw [hmD_k_act h_ht (hvk_inf.smul _) q₁₁, ((hlie_k.2 h_ht).2 hvk_inf).1 _, Matrix.mulVec_mulVec, ← Matrix.map_mul, h_mat_red]
      ext1 i; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.vecMulVec_apply, map_mul, m, Finset.sum_mul, map_sum, Finset.mul_sum, CommRingCat.hom_ofHom]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => rw [show New.tangentCoords z_k v_k j = tc j from rfl, htc_eq j]
      change (algebraMap k (DualNumber k) (X₁₀ i) * algebraMap k (DualNumber k) (ξ₁₀ j) *
        (DualNumber.eps * algebraMap k (DualNumber k) (tc j).snd) : DualNumber k) = _; ring

end MoritaLieLine
end Lib.HilbertGalois.Carayol
