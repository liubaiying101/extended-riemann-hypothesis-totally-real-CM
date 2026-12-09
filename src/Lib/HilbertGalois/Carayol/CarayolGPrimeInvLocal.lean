module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeLocalMat
import Lib.HilbertGalois.Carayol.CarayolGPrimeCompat
import Lib.HilbertGalois.Carayol.CarayolSimilHeckeDecomp

/-!
# Local Split-Unit Algebra for Double-Coset Weight Inversion

Proves multiplicativity and inversion for `carayolSplitUnitElem`, `h_{L₁} * h_S⁻¹ * h_{L₂}`, and
`splitT_local_uniq` (`h_{L₁}⁻¹ * h_{L₂} ∈ K' → L₁ = L₂`).
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section SplitUnitInvLocal

lemma carayolEvalAtE_splitUnitElem_self {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (x : (D.atFinPlace (w.below F))ˣ) :
    carayolEvalAtE D (cmCompositum F d) w (carayolSplitUnitElem w hstar x).val.val =
      carayolLocalQuatIncl D d w x.val := by
  change carayolEvalAtE D (cmCompositum F d) w (carayolSplitUnitRaw w x).val = _
  rw [carayolSplitUnitRaw, Units.val_mul, map_mul]
  have hs : carayolEvalAtE D (cmCompositum F d) w
      (carayolSingleAtE D d w (Units.map (carayolLocalQuatIncl D d w).toMonoidHom x)).val =
      carayolLocalQuatIncl D d w x.val :=
    QuaternionAlgebra.ext (by change (1 + New.singleAdele w _) w = _; simp)
      (by change (New.singleAdele w _) w = _; simp) (by change (New.singleAdele w _) w = _; simp)
      (by change (New.singleAdele w _) w = _; simp)
  have hne (q : (carayolLocalAlg D (cmCompositum F d) (star w))ˣ) :
      carayolEvalAtE D (cmCompositum F d) w (carayolSingleAtE D d (star w) q).val = 1 :=
    QuaternionAlgebra.ext
      (by change (1 + New.singleAdele (star w) _) w = 1; simp [New.singleAdele_of_ne hstar.symm])
      (by change (New.singleAdele (star w) _) w = 0; simp [New.singleAdele_of_ne hstar.symm])
      (by change (New.singleAdele (star w) _) w = 0; simp [New.singleAdele_of_ne hstar.symm])
      (by change (New.singleAdele (star w) _) w = 0; simp [New.singleAdele_of_ne hstar.symm])
  rw [hs, hne, mul_one]

omit [IsTotallyReal F] [Algebra F New.Ω] in
private def quatCastInv {D : QuatAlg F} {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂) :
    D.atFinPlace u₂ →+* D.atFinPlace u₁ where
  toFun x := h ▸ x
  map_one' := by subst h; rfl
  map_mul' _ _ := by subst h; rfl
  map_zero' := by subst h; rfl
  map_add' _ _ := by subst h; rfl

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma val_cast_unitsInv {D : QuatAlg F} {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂)
    (y : (D.atFinPlace u₂)ˣ) :
    ((h ▸ y : (D.atFinPlace u₁)ˣ) : D.atFinPlace u₁) = quatCastInv h y.val := by subst h; rfl

lemma splitUnitElem_mul {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (x y : (D.atFinPlace (w.below F))ˣ) :
    carayolSplitUnitElem w hstar (x * y) =
      carayolSplitUnitElem w hstar x * carayolSplitUnitElem w hstar y := by
  let E := cmCompositum F d
  apply Subtype.ext; apply Units.ext
  change (carayolSplitUnitRaw w (x * y)).val =
    (carayolSplitUnitRaw w x).val * (carayolSplitUnitRaw w y).val
  have hs (a : New.FinPlace E) (q : (carayolLocalAlg D E a)ˣ) :
      carayolEvalAtE D E a (carayolSingleAtE D d a q).val = q.val :=
    QuaternionAlgebra.ext (by change (1 + New.singleAdele a _) a = _; simp)
      (by change (New.singleAdele a _) a = _; simp) (by change (New.singleAdele a _) a = _; simp)
      (by change (New.singleAdele a _) a = _; simp)
  have hne {a b : New.FinPlace E} (hab : a ≠ b) (q : (carayolLocalAlg D E b)ˣ) :
      carayolEvalAtE D E a (carayolSingleAtE D d b q).val = 1 :=
    QuaternionAlgebra.ext (by change (1 + New.singleAdele b _) a = 1; simp [New.singleAdele_of_ne hab])
      (by change (New.singleAdele b _) a = 0; simp [New.singleAdele_of_ne hab])
      (by change (New.singleAdele b _) a = 0; simp [New.singleAdele_of_ne hab])
      (by change (New.singleAdele b _) a = 0; simp [New.singleAdele_of_ne hab])
  have hfull (u' : New.FinPlace E) :
      carayolEvalAtE D E u' (carayolSplitUnitRaw w (x * y)).val =
        carayolEvalAtE D E u' ((carayolSplitUnitRaw w x).val * (carayolSplitUnitRaw w y).val) := by
    have hev_w (z : (D.atFinPlace (w.below F))ˣ) :
        carayolEvalAtE D E w (carayolSplitUnitRaw w z).val = carayolLocalQuatIncl D d w z.val := by
      rw [carayolSplitUnitRaw, Units.val_mul, map_mul, hs, hne hstar.symm, mul_one]; rfl
    have hev_sw (z : (D.atFinPlace (w.below F))ˣ) :
        carayolEvalAtE D E (star w) (carayolSplitUnitRaw w z).val =
          carayolLocalQuatIncl D d (star w)
            ((star_place_below_eq w ▸ (⟨star z⁻¹.val, star z.val, by rw [← star_mul, z.mul_inv, star_one],
              by rw [← star_mul, z.inv_mul, star_one]⟩ : (D.atFinPlace (w.below F))ˣ)).val) := by
      rw [carayolSplitUnitRaw, Units.val_mul, map_mul, hne hstar, hs, one_mul]; rfl
    have hev_ne {u₀ : New.FinPlace E} (h1 : u₀ ≠ w) (h2 : u₀ ≠ star w)
        (z : (D.atFinPlace (w.below F))ˣ) :
        carayolEvalAtE D E u₀ (carayolSplitUnitRaw w z).val = 1 := by
      rw [carayolSplitUnitRaw, Units.val_mul, map_mul, hne h1, hne h2, mul_one]
    rw [map_mul]
    by_cases hw : u' = w
    · subst hw; rw [hev_w, hev_w, hev_w, Units.val_mul, map_mul]
    · by_cases hsw : u' = star w
      · subst hsw; rw [hev_sw, hev_sw, hev_sw, ← map_mul]
        congr 1
        rw [val_cast_unitsInv (star_place_below_eq w), val_cast_unitsInv (star_place_below_eq w),
          val_cast_unitsInv (star_place_below_eq w), ← map_mul]
        congr 1
        change star ((x * y)⁻¹.val) = star x⁻¹.val * star y⁻¹.val
        rw [_root_.mul_inv_rev, Units.val_mul, star_mul]
      · rw [hev_ne hw hsw, hev_ne hw hsw, hev_ne hw hsw, mul_one]
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> ext1 u'
  · exact congrArg QuaternionAlgebra.re (hfull u')
  · exact congrArg QuaternionAlgebra.imI (hfull u')
  · exact congrArg QuaternionAlgebra.imJ (hfull u')
  · exact congrArg QuaternionAlgebra.imK (hfull u')

lemma splitUnitElem_inv {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (x : (D.atFinPlace (w.below F))ˣ) :
    (carayolSplitUnitElem w hstar x)⁻¹ = carayolSplitUnitElem w hstar x⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← splitUnitElem_mul, mul_inv_cancel]
  apply Subtype.ext; apply Units.ext
  change (carayolSplitUnitRaw w 1).val = 1
  have h1 : (star_place_below_eq w ▸ (⟨star (1 : (D.atFinPlace (w.below F))ˣ)⁻¹.val,
      star (1 : (D.atFinPlace (w.below F))ˣ).val, by simp, by simp⟩ :
      (D.atFinPlace (w.below F))ˣ)) = 1 :=
    Units.ext <| by rw [val_cast_unitsInv (star_place_below_eq w)]; simp
  dsimp only [carayolSplitUnitRaw]
  rw [h1, map_one, map_one, map_one, map_one, mul_one]; rfl

lemma splitUnit_mul_Sinv_splitUnit {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (L₁ L₂ : CarayolDim1Subspace (w.below F)) :
    let v := w.below F
    let ϖ := New.uniformizer v
    let C (L : CarayolDim1Subspace v) := New.transposeGL (New.basicCosetRep L.1)
    let M := C L₁ * TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹] * C L₂
    carayolSimilCosetElem w hstar φ_v L₁ * (carayolSimilS w hstar φ_v)⁻¹ *
        carayolSimilCosetElem w hstar φ_v L₂ =
      carayolSplitUnitElem w hstar (Units.map φ_v.symm.toMonoidHom M) := by
  let v := w.below F; let ϖ := New.uniformizer v
  have hm : (TauCeti.diagGL ![ϖ, ϖ])⁻¹ = TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹] :=
    (eq_inv_of_mul_eq_one_left (Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp)).symm
  have hS : (carayolSimilS w hstar φ_v)⁻¹ =
      carayolSplitUnitElem w hstar (Units.map φ_v.symm.toMonoidHom (TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹])) := by
    rw [carayolSimilS, carayolSplitHeckeElem_eq_splitUnitElem, splitUnitElem_inv, ← map_inv, hm]
  rw [carayolSimilCosetElem, carayolSimilCosetElem, hS,
    ← splitUnitElem_mul, ← splitUnitElem_mul, ← map_mul, ← map_mul]

lemma splitT_local_uniq {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {K₀ : Subgroup (carayolSimilAdelic D d)} (w : New.FinPlace (cmCompositum F d))
    (hstar : star w ≠ w) (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hK₀_v_int : ∀ u ∈ K₀, ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
      e_u ∈ New.idelesUnitOff ∅ ∧
      u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
        carayolQuatInclAdelic D (cmCompositum F d) q_u ∧
      Units.map φ_v.toMonoidHom (D.evalAt (w.below F) q_u) ∈ New.localIntGL (Fin 2) (w.below F))
    {L₁ L₂ : CarayolDim1Subspace (w.below F)}
    (hu : (carayolSimilCosetElem w hstar φ_v L₁)⁻¹ * carayolSimilCosetElem w hstar φ_v L₂ ∈
      carayolSimilProIwahoriAt w₁ φ₁ K₀) : L₁ = L₂ := by
  let v := w.below F
  let C (L : CarayolDim1Subspace v) := New.transposeGL (New.basicCosetRep L.1)
  have hentry (u : carayolSimilAdelic D d) (hu₀ : u ∈ K₀)
      (M : GL (Fin 2) (New.LocField v))
      (hMu : (carayolSimilLocalMatrixAt w φ_v u).val = M.val.map (carayolLocFieldIncl d w))
      (i j : Fin 2) : M.val i j ∈ New.LocInt v := by
    obtain ⟨e_u, q_u, he_off, hu_eq, hMq⟩ := hK₀_v_int u hu₀
    let incl := carayolLocFieldIncl d w
    let M_q := Units.map φ_v.toMonoidHom (D.evalAt v q_u)
    have hloc : (carayolSimilLocalMatrixAt w φ_v u).val = e_u.val w • M_q.val.map incl := by
      change carayolLocalAlgHomAt w φ_v (carayolEvalAtE D (cmCompositum F d) w u.1.val) = _
      simp only [hu_eq, Units.val_mul, Units.coe_map, map_mul]
      have hce : carayolEvalAtE D (cmCompositum F d) w
          ((carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u.val) = ⟨e_u.val w, 0, 0, 0⟩ :=
        QuaternionAlgebra.ext rfl rfl rfl rfl
      rw [hce, carayolLocalAlgHomAt_smul, carayolEvalAtE_quatInclAdelic,
        carayolLocalAlgHomAt_localQuatIncl, smul_mul_assoc, one_mul]; rfl
    have heq : incl (M.val i j) = e_u.val w * incl (M_q.val i j) := by
      have h1 := congrFun (congrFun (hMu.symm.trans hloc) i) j
      simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] using h1
    have hve : Valued.v (e_u.val w) = 1 := New.mem_idelesUnitOff.mp he_off w (Set.notMem_empty w)
    change Valued.v (M.val i j) ≤ 1
    rw [← v_carayolLocFieldIncl_of_isSplit hstar, heq, map_mul, hve, one_mul,
      v_carayolLocFieldIncl_of_isSplit hstar]
    exact (New.mem_intGL.mp hMq).1 i j
  have hloc_elem (L_a L_b : CarayolDim1Subspace v) :
      (carayolSimilLocalMatrixAt w φ_v
          ((carayolSimilCosetElem w hstar φ_v L_a)⁻¹ * carayolSimilCosetElem w hstar φ_v L_b)).val =
        ((C L_a)⁻¹ * C L_b).val.map (carayolLocFieldIncl d w) := by
    have hsp : (carayolSimilCosetElem w hstar φ_v L_a)⁻¹ * carayolSimilCosetElem w hstar φ_v L_b =
        carayolSplitUnitElem w hstar (Units.map φ_v.symm.toMonoidHom ((C L_a)⁻¹ * C L_b)) := by
      rw [carayolSimilCosetElem, carayolSimilCosetElem, splitUnitElem_inv, ← splitUnitElem_mul,
        ← map_inv, ← map_mul]
    rw [hsp]
    change carayolLocalAlgHomAt w φ_v (carayolEvalAtE D (cmCompositum F d) w
      (carayolSplitUnitElem w hstar _).val.val) = _
    rw [carayolEvalAtE_splitUnitElem_self w hstar, carayolLocalAlgHomAt_localQuatIncl]
    change (φ_v (φ_v.symm ((C L_a)⁻¹ * C L_b).val)).map (carayolLocFieldIncl d w) = _
    rw [φ_v.apply_symm_apply]
  have hM_int : (C L₁)⁻¹ * C L₂ ∈ New.localIntGL (Fin 2) v := by
    refine New.mem_intGL.mpr ⟨hentry _ hu.1 _ (hloc_elem L₁ L₂), fun i j ↦ ?_⟩
    have hu_inv : (carayolSimilCosetElem w hstar φ_v L₂)⁻¹ * carayolSimilCosetElem w hstar φ_v L₁ ∈
        carayolSimilProIwahoriAt w₁ φ₁ K₀ := by
      have heq : ((carayolSimilCosetElem w hstar φ_v L₁)⁻¹ * carayolSimilCosetElem w hstar φ_v L₂)⁻¹ =
          (carayolSimilCosetElem w hstar φ_v L₂)⁻¹ * carayolSimilCosetElem w hstar φ_v L₁ := by group
      rw [← heq]; exact (carayolSimilProIwahoriAt w₁ φ₁ K₀).inv_mem hu
    simpa [_root_.mul_inv_rev] using hentry _ hu_inv.1 ((C L₂)⁻¹ * C L₁) (hloc_elem L₂ L₁) i j
  have htr : New.basicCosetRep L₂.1 * (New.basicCosetRep L₁.1)⁻¹ ∈ New.localIntGL (Fin 2) v := by
    have heq : New.transposeGL ((C L₁)⁻¹ * C L₂) = New.basicCosetRep L₂.1 * (New.basicCosetRep L₁.1)⁻¹ := by
      dsimp only [C]
      have h1 : New.transposeGL (New.transposeGL (New.basicCosetRep L₁.1))⁻¹ =
          (New.basicCosetRep L₁.1)⁻¹ := Units.ext (Matrix.transpose_transpose _)
      have h2 : New.transposeGL (New.transposeGL (New.basicCosetRep L₂.1)) =
          New.basicCosetRep L₂.1 := Units.ext (Matrix.transpose_transpose _)
      rw [show ∀ a b : GL (Fin 2) (New.LocField v), New.transposeGL (a * b) =
        New.transposeGL b * New.transposeGL a from fun a b ↦ Units.ext (Matrix.transpose_mul a.val b.val), h1, h2]
    rw [← heq]
    simp only [New.localIntGL, New.mem_intGL, New.val_transposeGL, Matrix.transpose_apply,
      show (New.transposeGL _ )⁻¹ = New.transposeGL _⁻¹ from Units.ext rfl]
    exact ⟨fun i j ↦ (New.mem_intGL.mp hM_int).1 j i, fun i j ↦ (New.mem_intGL.mp hM_int).2 j i⟩
  have hmem₁ := Eq.mp (congrArg (fun j ↦ New.basicCosetRep L₁.1 ∈ New.basicDoubleCoset (Fin 2) v j) L₁.2)
    (New.basicCosetRep_mem_basicDoubleCoset L₁.1)
  have hmem₂ := Eq.mp (congrArg (fun j ↦ New.basicCosetRep L₂.1 ∈ New.basicDoubleCoset (Fin 2) v j) L₂.2)
    (New.basicCosetRep_mem_basicDoubleCoset L₂.1)
  rw [New.mul_inv_mem_localIntGL_iff hmem₂ hmem₁, New.residueKer_basicCosetRep,
    New.residueKer_basicCosetRep] at htr
  exact Subtype.ext htr.symm

end SplitUnitInvLocal

end Lib.HilbertGalois.Carayol
