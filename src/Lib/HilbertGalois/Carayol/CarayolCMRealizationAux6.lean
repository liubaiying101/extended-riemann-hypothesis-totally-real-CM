module

public import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux5
public import Lib.HilbertGalois.Carayol.CarayolSimilHeckeDecomp
public import Lib.HilbertGalois.Carayol.CarayolSimilNormOne
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux3
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux4

/-!
# Carayol CM Realization Helpers (Part 6): Neat Level Membership & Congruence Cover

1. `mem_carayolNeatK0_of_splitUnitElem`: split-place `localIntGL` elements lie in `carayolNeatK0`.
2. `mem_carayolNeatK0_proIwahori_w1`: determinant-1 `proIwahori(w₁)` elements lie in `carayolNeatK0`.
3. `carayolNeatK0_contains_proIwahori_congr_off`: `carayolNeatK0` contains all scale-1 integral
   elements in `proIwahori(w₁)` that are congruent to `1 (mod M_congr)` away from `{w₁, star w₁}`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix
open scoped NumberField Matrix Quaternion

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section NeatK0Membership

lemma carayolSimilScaleVal_eq_one_of_mul_star {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (g : carayolSimilAdelic D d)
    (hg : g.val.val * carayolStarAdelic g.val.val = 1) :
    carayolSimilScaleVal g = 1 := by
  have h₁ := g.property.choose_spec.choose_spec.2
  have h₂ : g.val.val * carayolStarAdelic g.val.val =
      carayolCMInclAdelic D (cmCompositum F d)
        (New.finAdeleIncl ℚ (cmCompositum F d) ((1 : New.𝔸f ℚ) * ((1 : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))) := by
    rw [hg]; ext <;> simp [carayolCMInclAdelic]
  exact rat_pos_mul_unit_Ô_inj (carayolSimilScaleVal_pos g) one_pos
    (New.adeleMap_injective (algebraMap ℚ _) (congrArg QuaternionAlgebra.re (h₁.symm.trans h₂)))

omit [IsTotallyReal F] in
lemma carayolCMIncl_mem_adelicCarayolOrder {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e : (New.𝔸f (cmCompositum F d))ˣ} (he : e ∈ New.idelesUnitOff ∅) :
    (Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e).val ∈
      adelicCarayolOrder 𝒪 d := by
  let E := cmCompositum F d
  intro w'
  have hc_int : e.val w' ∈ New.LocInt w' :=
    New.mem_LocInt.mpr (New.mem_idelesUnitOff.mp he w' (Set.notMem_empty _)).le
  have heq : carayolEvalAtE D E w'
      (Units.map (carayolCMInclAdelic D E).toMonoidHom e).val =
      (algebraMap (New.LocField w') (carayolLocalAlg D E w') ∘
        algebraMap (New.LocInt w') (New.LocField w')) ⟨e.val w', hc_int⟩ :=
    QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
  rw [heq]; exact Subring.subset_closure (Or.inl ⟨⟨e.val w', hc_int⟩, rfl⟩)

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma localIntGL_det_v' {v : New.FinPlace F} (M : GL (Fin 2) (New.LocField v))
    (hM : M ∈ New.localIntGL (Fin 2) v) : Valued.v M.val.det = 1 := by
  have hm := New.mem_intGL.mp hM
  have hmul_le (a b : New.LocField v) (ha : a ∈ New.LocInt v) (hb : b ∈ New.LocInt v) :
      Valued.v (a * b) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' (New.mem_LocInt.mp ha) (New.mem_LocInt.mp hb)
  have hle (N : Matrix (Fin 2) (Fin 2) (New.LocField v)) (hN : ∀ i j, N i j ∈ New.LocInt v) :
      Valued.v N.det ≤ 1 := by
    rw [Matrix.det_fin_two]
    exact Valued.v.map_sub_le (hmul_le _ _ (hN 0 0) (hN 1 1)) (hmul_le _ _ (hN 0 1) (hN 1 0))
  have hdet_inv : M⁻¹.val.det = M.val.det⁻¹ := eq_inv_of_mul_eq_one_left
    (by rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one])
  have d2 := hle M⁻¹.val hm.2; rw [hdet_inv, map_inv₀] at d2
  exact le_antisymm (hle M.val hm.1) ((inv_le_one_iff₀.mp d2).resolve_left
    (not_le_of_gt (lt_of_le_of_ne zero_le
      ((Valuation.ne_zero_iff Valued.v).mpr (Matrix.isUnit_det_of_left_inverse M.inv_mul).ne_zero).symm)))

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma mem_localIntGL_exists_mat {v : New.FinPlace F} {M : GL (Fin 2) (New.LocField v)}
    (hM : M ∈ New.localIntGL (Fin 2) v) :
    ∃ M₀ : GL (Fin 2) (New.LocInt v),
      Matrix.GeneralLinearGroup.map (New.LocInt v).subtype M₀ = M := by
  have hm := New.mem_intGL.mp hM
  refine ⟨⟨Matrix.of fun i j ↦ ⟨M.val i j, hm.1 i j⟩,
      Matrix.of fun i j ↦ ⟨M⁻¹.val i j, hm.2 i j⟩, ?_, ?_⟩, ?_⟩
  · apply Matrix.ext; intro i j; apply Subtype.ext
    by_cases hij : i = j <;>
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hij] using
        congrFun (congrFun M.val_inv i) j
  · apply Matrix.ext; intro i j; apply Subtype.ext
    by_cases hij : i = j <;>
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hij] using
        congrFun (congrFun M.inv_val i) j
  · apply Units.ext; ext i j; rfl

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma evalAt_singleQuatUnit_ne' (D : QuatAlg F) {u v : New.FinPlace F} (h : u ≠ v)
    (x : (D.atFinPlace v)ˣ) : D.evalAt u (D.singleQuatUnit v x) = 1 := Units.ext <|
  QuaternionAlgebra.ext (by change (1 + New.singleAdele v (x.val.re - 1)) u = 1; simp [New.singleAdele_of_ne h])
    (by change New.singleAdele v x.val.imI u = 0; simp [New.singleAdele_of_ne h])
    (by change New.singleAdele v x.val.imJ u = 0; simp [New.singleAdele_of_ne h])
    (by change New.singleAdele v x.val.imK u = 0; simp [New.singleAdele_of_ne h])

theorem mem_carayolNeatK0_of_splitUnitElem {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {K : Subgroup D.QuatAdelic} (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    {τ₀ : InfinitePlace F} {wt : QuatWeight F} {f_D : IndefQuatFn D τ₀ wt}
    (hfK : ∀ u ∈ K, ∀ z g, f_D z (g * u) = f_D z g) (hf_ne : f_D ≠ 0)
    {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (χ_base : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (w₁ : New.FinPlace (cmCompositum F d)) (p_neat : ℕ)
    {w : New.FinPlace (cmCompositum F d)} (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hmax : IsMaximalCompactAt D K (w.below F) φ_v)
    (hp_w : (p_neat : 𝓞 (cmCompositum F d)) ∉ w.asIdeal)
    (hp_sw : (p_neat : 𝓞 (cmCompositum F d)) ∉ (star w).asIdeal)
    (hχ_unr : ∀ u : (New.LocField (star w))ˣ, Valued.v u.val = 1 →
      χ_base (New.locIdele (star w) u) = 1)
    (hsw_ne : star w ≠ w₁)
    {M : GL (Fin 2) (New.LocField (w.below F))}
    (hM : M ∈ New.localIntGL (Fin 2) (w.below F)) :
    carayolSplitUnitElem w hstar (Units.map φ_v.symm.toMonoidHom M) ∈
      carayolNeatK0 𝒪 K ω_D χ_base w₁ p_neat := by
  let E := cmCompositum F d
  let x : (D.atFinPlace (w.below F))ˣ := Units.map φ_v.symm.toMonoidHom M
  let u := carayolSplitUnitElem w hstar x
  let e_u := carayolSplitCentralFactor w x
  let q_u := D.singleQuatUnit (w.below F) x
  have hfac : u.1 = Units.map (carayolCMInclAdelic D E).toMonoidHom e_u *
      carayolQuatInclAdelic D E q_u := carayolSplitUnitElem_eq_cm_mul_quat w hstar x
  have hsc : carayolSimilScaleVal u = 1 :=
    carayolSimilScaleVal_eq_one_of_mul_star u (carayolSplitUnitRaw_mul_star w hstar x)
  let u_star : (New.LocField (star w))ˣ :=
    (Units.map ((carayolLocFieldIncl d (star w)).comp
      (carayolLocCast (star_place_below_eq w))).toMonoidHom
      (Units.map (quatNrd : D.atFinPlace (w.below F) →*₀ New.LocField (w.below F)).toMonoidHom x))⁻¹
  have hu_star_v : Valued.v u_star.val = 1 := by
    have hnrd : quatNrd x.val = M.val.det := by
      change quatNrd (φ_v.symm M.val) = M.val.det
      exact (quatNrd_algEquiv_mat_gen φ_v (φ_v.symm M.val)).trans
        (congrArg Matrix.det (φ_v.apply_symm_apply M.val))
    have hv_det : Valued.v M.val.det = 1 := localIntGL_det_v' M hM
    obtain ⟨r, -, hr⟩ := New.exists_v_locMap_eq_pow (algebraMap F E)
      (rfl : (star w).below F = (star w).below F)
    have hcast : ∀ {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂) (z : New.LocField u₂),
        Valued.v (carayolLocCast h z) = Valued.v z := fun h z ↦ by subst h; rfl
    have h1 : (u_star : New.LocField (star w)) =
        (carayolLocFieldIncl d (star w) (carayolLocCast (star_place_below_eq w) (quatNrd x.val)))⁻¹ := by
      simp [u_star]
    rw [h1, map_inv₀, carayolLocFieldIncl, hr, hcast, hnrd, hv_det, one_pow, inv_one]
  have he_off : e_u ∈ New.idelesUnitOff ∅ := New.mem_idelesUnitOff.mpr fun v' _ ↦ by
    by_cases hv' : v' = star w
    · subst hv'; change Valued.v ((New.locIdele (star w) u_star).val (star w)) = 1
      rw [New.locIdele_apply_self]; exact hu_star_v
    · change Valued.v ((New.locIdele (star w) u_star).val v') = 1
      rw [New.locIdele_apply_of_ne hv', map_one]
  have hχ_one : χ_base e_u = 1 := hχ_unr u_star hu_star_v
  have hv_w1 : Valued.v (e_u.val w₁ - 1) < 1 := by
    change Valued.v ((New.locIdele (star w) u_star).val w₁ - 1) < 1
    rw [New.locIdele_apply_of_ne hsw_ne.symm, sub_self, map_zero]; exact zero_lt_one
  obtain ⟨M₀, hM₀⟩ := mem_localIntGL_exists_mat hM
  have hq_dual : q_u ∈ carayolDualLevel D K ω_D := by
    have hmax_dual := isMaximalCompactAt_carayolDualLevel (w.below F) φ_v hmax hfK hf_ne hω
    have hM₀' : Matrix.GeneralLinearGroup.map
        (algebraMap (New.LocInt (w.below F)) (New.LocField (w.below F))) M₀ = M := hM₀
    simpa [q_u, x, hM₀'] using hmax_dual.1 M₀
  have hq_ord : q_u ∈ D.adelicOrderUnits 𝒪 := hK_le (carayolDualLevel_le K ω_D hq_dual)
  have hu_ord : u.val.val ∈ adelicCarayolOrder 𝒪 d := by
    have heq : u.val.val =
        (Units.map (carayolCMInclAdelic D E).toMonoidHom e_u).val *
          (carayolQuatInclAdelic D E q_u).val := by
      simpa using congrArg Units.val hfac
    rw [heq]
    exact (adelicCarayolOrder 𝒪 d).mul_mem (carayolCMIncl_mem_adelicCarayolOrder 𝒪 d he_off)
      (fun w' ↦ carayolLocalQuatIncl_mem_localOrder 𝒪 d w' (hq_ord (w'.below F)).1)
  have hui_ord : (u⁻¹).val.val ∈ adelicCarayolOrder 𝒪 d := by
    have heq : (u⁻¹).val.val =
        (carayolQuatInclAdelic D E q_u⁻¹).val *
          (Units.map (carayolCMInclAdelic D E).toMonoidHom e_u⁻¹).val := by
      have h1 : (u⁻¹).val = (carayolQuatInclAdelic D E q_u)⁻¹ *
          (Units.map (carayolCMInclAdelic D E).toMonoidHom e_u)⁻¹ := by
        simpa using congrArg (·⁻¹) hfac
      simpa [map_inv] using congrArg Units.val h1
    rw [heq]
    exact (adelicCarayolOrder 𝒪 d).mul_mem
      (fun w' ↦ carayolLocalQuatIncl_mem_localOrder 𝒪 d w' (hq_ord (w'.below F)).2)
      (carayolCMIncl_mem_adelicCarayolOrder 𝒪 d ((New.idelesUnitOff ∅).inv_mem he_off))
  refine ⟨hsc, hu_ord, hui_ord, fun w' hpw' ↦ ⟨0, (localCarayolOrder 𝒪 d w').zero_mem, ?_⟩,
    e_u, q_u, he_off, hfac, hχ_one, hq_dual, hv_w1⟩
  have hw'_ne_sw : w' ≠ star w := fun h ↦ hp_sw (h ▸ hpw')
  have hw'_bel_ne : w'.below F ≠ w.below F := fun h ↦ by
    apply hp_w
    have hpF : (p_neat : 𝓞 F) ∈ (w'.below F).asIdeal :=
      Ideal.mem_comap.mpr (by simpa using hpw')
    rw [h] at hpF; simpa [New.FinPlace.below] using hpF
  have he_w' : carayolEvalAtE D E w'
      (Units.map (carayolCMInclAdelic D E).toMonoidHom e_u).val = 1 := by
    have h1 : e_u.val w' = 1 := by
      dsimp [e_u, carayolSplitCentralFactor]; exact New.locIdele_apply_of_ne hw'_ne_sw _
    exact QuaternionAlgebra.ext h1 (map_zero _) (map_zero _) (map_zero _)
  have hq_w' : carayolEvalAtE D E w' (carayolQuatInclAdelic D E q_u).val = 1 := by
    have h1 : (D.evalAt (w'.below F) q_u).val = 1 :=
      congrArg Units.val (evalAt_singleQuatUnit_ne' D hw'_bel_ne x)
    have h2 : carayolEvalAtE D E w' (carayolQuatInclAdelic D E q_u).val =
        carayolLocalQuatIncl D d w' (D.evalAt (w'.below F) q_u).val :=
      QuaternionAlgebra.ext (New.adeleMap_apply (algebraMap F E) rfl _)
        (New.adeleMap_apply (algebraMap F E) rfl _) (New.adeleMap_apply (algebraMap F E) rfl _)
        (New.adeleMap_apply (algebraMap F E) rfl _)
    rw [h2, h1, map_one]
  have hu_w' : carayolEvalAtE D E w' u.val.val = 1 := by
    have heq := congrArg (carayolEvalAtE D E w') (congrArg Units.val hfac)
    rw [Units.val_mul, map_mul] at heq; exact heq.trans (by rw [he_w', hq_w', mul_one])
  rw [hu_w', smul_zero, add_zero]

theorem mem_carayolNeatK0_proIwahori_w1 {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {K : Subgroup D.QuatAdelic} (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    {τ₀ : InfinitePlace F} {wt : QuatWeight F} {f_D : IndefQuatFn D τ₀ wt}
    (hfK : ∀ u ∈ K, ∀ z g, f_D z (g * u) = f_D z g) (hf_ne : f_D ≠ 0)
    {ω_D : (New.𝔸f F)ˣ →* ℂˣ}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D c : ℂ) • f_D z g)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (χ_base : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (w₁ : New.FinPlace (cmCompositum F d)) (p_neat : ℕ)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hmax₁ : IsMaximalCompactAt D K (w₁.below F) φ₁)
    (hp_w1 : (p_neat : 𝓞 F) ∉ (w₁.below F).asIdeal)
    {M : GL (Fin 2) (New.LocField (w₁.below F))}
    (hM : M ∈ New.proIwahori (n := Fin 2) (F := New.LocField (w₁.below F)))
    (hdet : (D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M) : D.QuatAdelic) ∈
      carayolQuatNormOne D) :
    carayolD1ToSimil d ⟨D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M), hdet⟩ ∈
      carayolNeatK0 𝒪 K ω_D χ_base w₁ p_neat := by
  let E := cmCompositum F d
  let q_u := D.singleQuatUnit (w₁.below F) (Units.map φ₁.symm.toMonoidHom M)
  let u := carayolD1ToSimil d ⟨q_u, hdet⟩
  have hM_int : M ∈ New.localIntGL (Fin 2) (w₁.below F) :=
    New.mem_intGL.mpr ⟨fun i j ↦ New.mem_LocInt.mpr ((New.mem_proIwahori.mp hM).1 i j),
      fun i j ↦ New.mem_LocInt.mpr ((New.mem_proIwahori.mp ((New.proIwahori).inv_mem hM)).1 i j)⟩
  obtain ⟨M₀, hM₀⟩ := mem_localIntGL_exists_mat hM_int
  have hq_dual : q_u ∈ carayolDualLevel D K ω_D := by
    have hmax_dual := isMaximalCompactAt_carayolDualLevel (w₁.below F) φ₁ hmax₁ hfK hf_ne hω
    have hM₀' : Matrix.GeneralLinearGroup.map
        (algebraMap (New.LocInt (w₁.below F)) (New.LocField (w₁.below F))) M₀ = M := hM₀
    simpa [q_u, hM₀'] using hmax_dual.1 M₀
  have hq_ord : q_u ∈ D.adelicOrderUnits 𝒪 := hK_le (carayolDualLevel_le K ω_D hq_dual)
  refine ⟨carayolD1ToSimil_scale_eq_one d ⟨q_u, hdet⟩,
    fun w' ↦ carayolLocalQuatIncl_mem_localOrder 𝒪 d w' (hq_ord (w'.below F)).1,
    fun w' ↦ carayolLocalQuatIncl_mem_localOrder 𝒪 d w' (hq_ord (w'.below F)).2,
    fun w' hpw' ↦ ⟨0, (localCarayolOrder 𝒪 d w').zero_mem, ?_⟩,
    1, q_u, (New.idelesUnitOff ∅).one_mem, by rw [map_one, one_mul]; rfl, map_one _, hq_dual, by simp⟩
  have hw'_bel_ne : w'.below F ≠ w₁.below F := fun h ↦ by
    apply hp_w1
    have hpF : (p_neat : 𝓞 F) ∈ (w'.below F).asIdeal :=
      Ideal.mem_comap.mpr (by simpa using hpw')
    rwa [h] at hpF
  have hq_w' : carayolEvalAtE D E w' u.val.val = 1 := by
    have h1 : (D.evalAt (w'.below F) q_u).val = 1 :=
      congrArg Units.val (evalAt_singleQuatUnit_ne' D hw'_bel_ne _)
    have h2 : carayolEvalAtE D E w' (carayolQuatInclAdelic D E q_u).val =
        carayolLocalQuatIncl D d w' (D.evalAt (w'.below F) q_u).val :=
      QuaternionAlgebra.ext (New.adeleMap_apply (algebraMap F E) rfl _)
        (New.adeleMap_apply (algebraMap F E) rfl _) (New.adeleMap_apply (algebraMap F E) rfl _)
        (New.adeleMap_apply (algebraMap F E) rfl _)
    change carayolEvalAtE D E w' (carayolQuatInclAdelic D E q_u).val = 1
    rw [h2, h1, map_one]
  rw [hq_w', smul_zero, add_zero]

lemma lift_proIwahori_to_below_intGL {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d)) (hw₁_star : star w₁ ≠ w₁)
    {M_loc : GL (Fin 2) (New.LocField w₁)}
    (hk_pro : M_loc ∈ New.proIwahori (n := Fin 2) (F := New.LocField w₁)) :
    ∃ M₀ : GL (Fin 2) (New.LocField (w₁.below F)),
      M₀ ∈ New.localIntGL (Fin 2) (w₁.below F) ∧
      M₀.val.map (carayolLocFieldIncl d w₁) = M_loc.val := by
  let E := cmCompositum F d
  have hM_pro := New.mem_proIwahori.mp hk_pro
  have hM_int (i j) : M_loc.val i j ∈ New.LocInt w₁ := New.mem_LocInt.mpr (hM_pro.1 i j)
  have hsurj := surjective_carayolLocFieldIncl_of_star_ne hw₁_star
  choose a0 ha0_int ha0_eq using fun i j ↦ hsurj.2 (M_loc.val i j) (hM_int i j)
  let A₀ : Matrix (Fin 2) (Fin 2) (New.LocInt (w₁.below F)) :=
    Matrix.of fun i j ↦ ⟨a0 i j, ha0_int i j⟩
  have hA₀_map : (A₀.map (algebraMap (New.LocInt (w₁.below F)) (New.LocField (w₁.below F)))).map
      (carayolLocFieldIncl d w₁) = M_loc.val := by
    apply Matrix.ext; intro i j; exact ha0_eq i j
  have hdet_v1 : Valued.v M_loc.val.det = 1 := by
    have hsub1 : Valued.v (M_loc.val.det - 1) < 1 := by
      have hd : M_loc.val.det - 1 = (M_loc.val 0 0 - 1) * M_loc.val 1 1 +
          (M_loc.val 1 1 - 1) - M_loc.val 0 1 * M_loc.val 1 0 := by rw [Matrix.det_fin_two]; ring
      rw [hd]
      refine Valued.v.map_sub_lt (Valued.v.map_add_lt ?_ (hM_pro.2.2 1)) ?_
      · rw [map_mul]; exact mul_lt_one_of_lt_of_le (hM_pro.2.2 0) (hM_pro.1 1 1)
      · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le (hM_pro.2.1 1 0 (by decide)) (hM_pro.1 0 1)
    have hle : Valued.v M_loc.val.det ≤ 1 := by
      rw [show M_loc.val.det = 1 + (M_loc.val.det - 1) by ring]
      exact Valued.v.map_add_le (by rw [map_one]) hsub1.le
    refine le_antisymm hle (not_lt.mp fun hlt ↦ ?_)
    have h1 : Valued.v (1 : New.LocField w₁) < 1 := by
      rw [show (1 : New.LocField w₁) = M_loc.val.det - (M_loc.val.det - 1) by ring]
      exact Valued.v.map_sub_lt hlt hsub1
    rw [map_one] at h1; exact lt_irrefl _ h1
  have hdet₀_v1 : Valued.v (A₀.map (New.LocInt (w₁.below F)).subtype).det = 1 := by
    obtain ⟨r, hr0, hr⟩ := New.exists_v_locMap_eq_pow (algebraMap F E) (rfl : w₁.below F = w₁.below F)
    have hdet_eq : carayolLocFieldIncl d w₁ (A₀.map (New.LocInt (w₁.below F)).subtype).det =
        M_loc.val.det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply,
        show (A₀.map (New.LocInt (w₁.below F)).subtype).map (carayolLocFieldIncl d w₁) =
          M_loc.val from hA₀_map]
    have hpow : Valued.v (A₀.map (New.LocInt (w₁.below F)).subtype).det ^ r = 1 := by
      rw [← hr]; change Valued.v (carayolLocFieldIncl d w₁ _) = 1; rw [hdet_eq, hdet_v1]
    exact (pow_eq_one_iff_of_nonneg zero_le hr0).mp hpow
  have hdet₀_ne : (A₀.map (New.LocInt (w₁.below F)).subtype).det ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hdet₀_v1; exact zero_ne_one hdet₀_v1
  let d₀_inv : New.LocInt (w₁.below F) :=
    ⟨(A₀.map (New.LocInt (w₁.below F)).subtype).det⁻¹,
      New.mem_LocInt.mpr (by rw [map_inv₀, hdet₀_v1, inv_one])⟩
  have hd₀_mul : d₀_inv * A₀.det = 1 := by
    apply Subtype.ext
    change d₀_inv.1 * (New.LocInt (w₁.below F)).subtype A₀.det = 1
    rw [RingHom.map_det]
    exact inv_mul_cancel₀ hdet₀_ne
  let M₀_int : GL (Fin 2) (New.LocInt (w₁.below F)) :=
    { val := A₀
      inv := d₀_inv • A₀.adjugate
      val_inv := by
        rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hd₀_mul, one_smul]
      inv_val := by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hd₀_mul, one_smul] }
  exact ⟨Matrix.GeneralLinearGroup.map (New.LocInt (w₁.below F)).subtype M₀_int, ⟨M₀_int, rfl⟩, hA₀_map⟩

end NeatK0Membership

end Lib.HilbertGalois.Carayol
