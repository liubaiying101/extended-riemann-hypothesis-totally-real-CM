module

public import Lib.HilbertGalois.Carayol.CarayolSimilModuliPoint
import Lib.HilbertGalois.Carayol.CarayolSimilNormOne

/-!
# Split-Place Hecke Decomposition `G'(𝔸_f) = (𝔸_{E_d}^f)ˣ · Dˣ(𝔸_F^f)`

* `carayolSplitCentralFactor`: the central `E_d`-idele factor supported at `star w` carrying
  `(nrd x)⁻¹`.
* `carayolSplitUnitElem_eq_cm_mul_quat`: master decomposition of `carayolSplitUnitElem w hstar x`
  as `ι_E(carayolSplitCentralFactor w x) * ι_D(D.singleQuatUnit (w.below F) x)`.
* `carayolSplitHeckeElem_eq_splitUnitElem`: identifies `carayolSplitHeckeElem w hstar φ_v a b`
  with `carayolSplitUnitElem w hstar (φ_v.symm (diagGL ![a, b]))`.
* `carayolSplitCentralFactor_coset_val` & `carayolSplitCentralFactor_S_val`: exact evaluation of
  the `T_v` and `S_v` central factors under any character `χ` unramified at `star w`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix
open scoped NumberField Quaternion Matrix

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [Field F] [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma quat_mul_star_eq_nrd' {R : Type*} [CommRing R] {a b : R} (q : ℍ[R, a, b]) :
    q * star q = ⟨quatNrd q, 0, 0, 0⟩ := by
  rcases q with ⟨_, _, _, _⟩
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatNrd] <;> ring

omit [IsTotallyReal F] [Algebra F New.Ω] in
/-- Transport ring isomorphism `LocField u₂ →+* LocField u₁` along `u₁ = u₂`. -/
def carayolLocCast {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂) : New.LocField u₂ →+* New.LocField u₁ where
  toFun x := h ▸ x
  map_one' := by subst h; rfl
  map_mul' _ _ := by subst h; rfl
  map_zero' := by subst h; rfl
  map_add' _ _ := by subst h; rfl

/-- Central `E_d`-idele factor supported at `star w` carrying `(nrd x)⁻¹` in the decomposition
`carayolSplitUnitElem w hstar x = ι_E(c_x) * ι_D(singleQuatUnit v x)`. -/
def carayolSplitCentralFactor {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d))
    (x : (D.atFinPlace (w.below F))ˣ) : (New.𝔸f (cmCompositum F d))ˣ :=
  New.locIdele (star w)
    (Units.map ((carayolLocFieldIncl d (star w)).comp
      (carayolLocCast (star_place_below_eq w))).toMonoidHom
      (Units.map (quatNrd : D.atFinPlace (w.below F) →*₀ New.LocField (w.below F)).toMonoidHom x)⁻¹)

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma quat_inv_nrd_mul_eq_star_inv {D : QuatAlg F} {v : New.FinPlace F}
    (x : (D.atFinPlace v)ˣ) :
    (⟨(quatNrd x.val)⁻¹, 0, 0, 0⟩ : D.atFinPlace v) * x.val = star (x⁻¹ : (D.atFinPlace v)ˣ).val := by
  have hxn : x.val * star x.val = ⟨quatNrd x.val, 0, 0, 0⟩ := quat_mul_star_eq_nrd' x.val
  have hn_ne : quatNrd x.val ≠ 0 := (x.isUnit.map (quatNrd : _ →*₀ _)).ne_zero
  have hinv_eq : (x⁻¹ : (D.atFinPlace v)ˣ).val = star x.val * ⟨(quatNrd x.val)⁻¹, 0, 0, 0⟩ := by
    have hmul : x.val * (star x.val * ⟨(quatNrd x.val)⁻¹, 0, 0, 0⟩) = 1 := by
      rw [← mul_assoc, hxn]; ext <;> simp [hn_ne]
    calc (x⁻¹ : (D.atFinPlace v)ˣ).val
        = (x⁻¹ : (D.atFinPlace v)ˣ).val * (x.val * (star x.val * ⟨(quatNrd x.val)⁻¹, 0, 0, 0⟩)) := by
          rw [hmul, mul_one]
      _ = star x.val * ⟨(quatNrd x.val)⁻¹, 0, 0, 0⟩ := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rw [hinv_eq, star_mul, star_star]
  have hst_c : star (⟨(quatNrd x.val)⁻¹, 0, 0, 0⟩ : D.atFinPlace v) = ⟨(quatNrd x.val)⁻¹, 0, 0, 0⟩ := by
    ext <;> simp
  rw [hst_c]

/-- **Master split-place decomposition**: `carayolSplitUnitElem w hstar x` equals the product of
the central `E_d`-idele `carayolSplitCentralFactor w x` (supported at `star w`) and the `Dˣ(𝔸_f)`
element `D.singleQuatUnit (w.below F) x`. -/
theorem carayolSplitUnitElem_eq_cm_mul_quat {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (x : (D.atFinPlace (w.below F))ˣ) :
    (carayolSplitUnitElem w hstar x).val =
      Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom
        (carayolSplitCentralFactor w x) *
      carayolQuatInclAdelic D (cmCompositum F d) (D.singleQuatUnit (w.below F) x) := by
  let E := cmCompositum F d
  have hs (u : New.FinPlace E) (y : (carayolLocalAlg D E u)ˣ) :
      carayolEvalAtE D E u (carayolSingleAtE D d u y).val = y.val :=
    QuaternionAlgebra.ext (by change (1 + New.singleAdele u (y.val.re - 1)) u = y.val.re; simp)
      (by change (New.singleAdele u y.val.imI) u = y.val.imI; simp)
      (by change (New.singleAdele u y.val.imJ) u = y.val.imJ; simp)
      (by change (New.singleAdele u y.val.imK) u = y.val.imK; simp)
  have hne {u₁ u₂ : New.FinPlace E} (h : u₁ ≠ u₂) (y : (carayolLocalAlg D E u₂)ˣ) :
      carayolEvalAtE D E u₁ (carayolSingleAtE D d u₂ y).val = 1 :=
    QuaternionAlgebra.ext
      (by change (1 + New.singleAdele u₂ (y.val.re - 1)) u₁ = 1; simp [New.singleAdele_of_ne h])
      (by change (New.singleAdele u₂ y.val.imI) u₁ = 0; simp [New.singleAdele_of_ne h])
      (by change (New.singleAdele u₂ y.val.imJ) u₁ = 0; simp [New.singleAdele_of_ne h])
      (by change (New.singleAdele u₂ y.val.imK) u₁ = 0; simp [New.singleAdele_of_ne h])
  have h_incl (w' : New.FinPlace E) (g : D.QuatAdelic) :
      carayolEvalAtE D E w' (carayolQuatInclAdelic D E g).val =
        carayolLocalQuatIncl D d w' (D.evalAt (w'.below F) g).val :=
    QuaternionAlgebra.ext (New.adeleMap_apply (algebraMap F E) rfl _)
      (New.adeleMap_apply (algebraMap F E) rfl _)
      (New.adeleMap_apply (algebraMap F E) rfl _) (New.adeleMap_apply (algebraMap F E) rfl _)
  have h_cm (w' : New.FinPlace E) (e : (New.𝔸f E)ˣ) :
      carayolEvalAtE D E w' (Units.map (carayolCMInclAdelic D E).toMonoidHom e).val =
        ⟨e.val w', 0, 0, 0⟩ := rfl
  have h_dself : (D.evalAt (w.below F) (D.singleQuatUnit (w.below F) x)).val = x.val :=
    QuaternionAlgebra.ext (by change (1 + New.singleAdele _ _) _ = _; simp)
      (by change New.singleAdele _ _ _ = _; simp) (by change New.singleAdele _ _ _ = _; simp)
      (by change New.singleAdele _ _ _ = _; simp)
  have h_dne {u : New.FinPlace F} (hu : u ≠ w.below F) :
      (D.evalAt u (D.singleQuatUnit (w.below F) x)).val = 1 :=
    QuaternionAlgebra.ext (by change (1 + New.singleAdele _ _) u = 1; simp [hu])
      (by change New.singleAdele _ _ u = 0; simp [hu]) (by change New.singleAdele _ _ u = 0; simp [hu])
      (by change New.singleAdele _ _ u = 0; simp [hu])
  have h_at (w' : New.FinPlace E) :
      carayolEvalAtE D E w' (carayolSplitUnitRaw w x).val =
        carayolEvalAtE D E w' (Units.map (carayolCMInclAdelic D E).toMonoidHom
          (carayolSplitCentralFactor w x) * carayolQuatInclAdelic D E (D.singleQuatUnit (w.below F) x)).val := by
    rw [Units.val_mul, map_mul, h_cm, h_incl]
    by_cases h1 : w' = w
    · subst h1
      rw [carayolSplitUnitRaw, Units.val_mul, map_mul, hs, hne hstar.symm, mul_one,
        carayolSplitCentralFactor, New.locIdele_apply_of_ne hstar.symm,
        show (⟨1, 0, 0, 0⟩ : carayolLocalAlg D E w') = 1 from rfl, one_mul, h_dself]; rfl
    · by_cases h2 : w' = star w
      · subst h2
        rw [carayolSplitUnitRaw, Units.val_mul, map_mul, hne hstar, hs, one_mul,
          carayolSplitCentralFactor, New.locIdele_apply_self]
        have h_inv_val : ((Units.map (quatNrd : D.atFinPlace (w.below F) →*₀ New.LocField (w.below F)).toMonoidHom x)⁻¹ :
            (New.LocField (w.below F))ˣ).val = (quatNrd x.val)⁻¹ := by
          have hm := congrArg Units.val (inv_mul_cancel
            (Units.map (quatNrd : D.atFinPlace (w.below F) →*₀ New.LocField (w.below F)).toMonoidHom x))
          rw [Units.val_mul, Units.val_one] at hm
          exact eq_inv_of_mul_eq_one_left hm
        have h_rhs : ((Units.map ((carayolLocFieldIncl d (star w)).comp
              (carayolLocCast (star_place_below_eq w))).toMonoidHom
              (Units.map (quatNrd : D.atFinPlace (w.below F) →*₀ New.LocField (w.below F)).toMonoidHom x)⁻¹) :
            New.LocField (star w)) =
            carayolLocFieldIncl d (star w) (carayolLocCast (star_place_below_eq w) (quatNrd x.val)⁻¹) := by
          change carayolLocFieldIncl d (star w) (carayolLocCast (star_place_below_eq w) _) = _
          rw [h_inv_val]
        rw [h_rhs]
        have h_star_eq {u : New.FinPlace F} (hu : u = w.below F)
            (ιF : New.LocField u →+* New.LocField (star w))
            (hmap : D.atFinPlace u →+* carayolLocalAlg D E (star w))
            (h0 : ∀ c : New.LocField u, hmap ⟨c, 0, 0, 0⟩ = ⟨ιF c, 0, 0, 0⟩) :
            hmap (hu ▸ (⟨star x⁻¹.val, star x.val, by rw [← star_mul, x.mul_inv, star_one],
                by rw [← star_mul, x.inv_mul, star_one]⟩ : (D.atFinPlace (w.below F))ˣ)).val =
              ⟨ιF (carayolLocCast hu (quatNrd x.val)⁻¹), 0, 0, 0⟩ *
                hmap (D.evalAt u (D.singleQuatUnit (w.below F) x)).val := by
          subst hu
          change hmap (star x⁻¹.val) = _
          rw [h_dself, ← quat_inv_nrd_mul_eq_star_inv x, map_mul, h0]; rfl
        exact h_star_eq (star_place_below_eq w) (carayolLocFieldIncl d (star w))
          (carayolLocalQuatIncl D d (star w)) fun c ↦ by
            change (⟨carayolLocFieldIncl d (star w) c, carayolLocFieldIncl d (star w) 0,
              carayolLocFieldIncl d (star w) 0, carayolLocFieldIncl d (star w) 0⟩ : carayolLocalAlg D E (star w)) = _
            simp [map_zero]
      · have hb_ne : w'.below F ≠ w.below F := fun hb ↦
          (cmCompositum_places_above_eq_pair hb).elim h1 h2
        rw [carayolSplitUnitRaw, Units.val_mul, map_mul, hne h1, hne h2, mul_one,
          carayolSplitCentralFactor, New.locIdele_apply_of_ne h2,
          show (⟨1, 0, 0, 0⟩ : carayolLocalAlg D E w') = 1 from rfl, one_mul, h_dne hb_ne, map_one]
  exact Units.ext (QuaternionAlgebra.ext
    (by ext1 w'; exact congrArg QuaternionAlgebra.re (h_at w'))
    (by ext1 w'; exact congrArg QuaternionAlgebra.imI (h_at w'))
    (by ext1 w'; exact congrArg QuaternionAlgebra.imJ (h_at w'))
    (by ext1 w'; exact congrArg QuaternionAlgebra.imK (h_at w')))

/-- `carayolSplitHeckeElem` equals `carayolSplitUnitElem` at `φ_v.symm (diagGL ![a, b])`. -/
theorem carayolSplitHeckeElem_eq_splitUnitElem {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (a b : (New.LocField (w.below F))ˣ) :
    carayolSplitHeckeElem w hstar φ_v a b =
      carayolSplitUnitElem w hstar (Units.map φ_v.symm.toMonoidHom (TauCeti.diagGL ![a, b])) := by
  let x : (D.atFinPlace (w.below F))ˣ := Units.map φ_v.symm.toMonoidHom (TauCeti.diagGL ![a, b])
  let y : (D.atFinPlace (w.below F))ˣ := Units.map φ_v.symm.toMonoidHom (TauCeti.diagGL ![b⁻¹, a⁻¹])
  have hst : (⟨star x⁻¹.val, star x.val, by rw [← star_mul, x.mul_inv, star_one],
      by rw [← star_mul, x.inv_mul, star_one]⟩ : (D.atFinPlace (w.below F))ˣ) = y := by
    apply Units.ext
    have hxn : quatNrd x.val = a.val * b.val := by
      change quatNrd (φ_v.symm (TauCeti.diagGL ![a, b]).val) = _; rw [quatNrd_phi_symm_eq_det]; simp
    have hm2 : (TauCeti.diagGL ![b⁻¹, a⁻¹]).val = (a.val * b.val)⁻¹ • (TauCeti.diagGL ![a, b]).val := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, smul_eq_mul]
      rw [mul_comm b.val⁻¹ a.val⁻¹, mul_assoc, inv_mul_cancel₀ b.ne_zero, mul_one]
    have hy_eq : y.val = (⟨(quatNrd x.val)⁻¹, 0, 0, 0⟩ : D.atFinPlace (w.below F)) * x.val := by
      rw [hxn]
      have h1 : y.val = (a.val * b.val)⁻¹ • x.val := by
        change φ_v.symm (TauCeti.diagGL ![b⁻¹, a⁻¹]).val = _; rw [hm2, map_smul]; rfl
      rw [h1]; rcases x.val with ⟨_, _, _, _⟩; ext <;> simp [smul_eq_mul]
    exact (quat_inv_nrd_mul_eq_star_inv x).symm.trans hy_eq.symm
  refine Subtype.ext ?_
  change carayolSplitHeckeRaw w φ_v a b = carayolSplitUnitRaw w x
  dsimp only [carayolSplitHeckeRaw, carayolSplitUnitRaw]
  exact congrArg (fun z ↦ carayolSingleAtE D d w (Units.map (carayolLocalQuatIncl D d w).toMonoidHom x) *
    carayolSingleAtE D d (star w) (Units.map (carayolLocalQuatIncl D d (star w)).toMonoidHom z))
    (congrArg (star_place_below_eq w ▸ ·) hst.symm)

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma v_carayolLocCast {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂) (z : New.LocField u₂) :
    Valued.v (carayolLocCast h z) = Valued.v z := by subst h; rfl

/-- If `χ : (𝔸_E^f)ˣ →* ℂˣ` is unramified at `star w`, the central factor of `carayolSimilCosetElem`
evaluates under `χ` to `(χ (New.locIdele (star w) (New.uniformizer (star w))))⁻¹`, independent of `L`. -/
theorem carayolSplitCentralFactor_coset_val {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (L : CarayolDim1Subspace (w.below F))
    {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    (hunr : ∀ u : (New.LocField (star w))ˣ, Valued.v u.val = 1 → χ (New.locIdele (star w) u) = 1) :
    χ (carayolSplitCentralFactor w
        (Units.map φ_v.symm.toMonoidHom (New.transposeGL (New.basicCosetRep L.1)))) =
      (χ (New.locIdele (star w) (New.uniformizer (star w))))⁻¹ := by
  let x := Units.map φ_v.symm.toMonoidHom (New.transposeGL (New.basicCosetRep L.1))
  let y : (New.LocField (star w))ˣ :=
    Units.map ((carayolLocFieldIncl d (star w)).comp
      (carayolLocCast (star_place_below_eq w))).toMonoidHom
      (Units.map (quatNrd : D.atFinPlace (w.below F) →*₀ New.LocField (w.below F)).toMonoidHom x)⁻¹
  have hmem : New.transposeGL (New.basicCosetRep L.1) ∈ New.basicDoubleCoset (Fin 2) (w.below F) 1 :=
    New.transposeGL_mem_basicDoubleCoset.mpr
      (Eq.mp (congrArg (fun j ↦ New.basicCosetRep L.1 ∈ New.basicDoubleCoset (Fin 2) (w.below F) j) L.2)
        (New.basicCosetRep_mem_basicDoubleCoset L.1))
  have hv_det : Valued.v (quatNrd x.val) = WithZero.exp (-1) := by
    change Valued.v (quatNrd (φ_v.symm (New.transposeGL (New.basicCosetRep L.1)).val)) = _
    rw [quatNrd_phi_symm_eq_det]; simpa using hmem.2.2
  have hv_y : Valued.v y.val = WithZero.exp 1 := by
    have hsw : star (star w) ≠ star w := by rwa [star_star, ne_comm]
    have hy_val : y.val = carayolLocFieldIncl d (star w) (carayolLocCast (star_place_below_eq w)
        ((Units.map (quatNrd : D.atFinPlace (w.below F) →*₀ New.LocField (w.below F)).toMonoidHom x)⁻¹ :
          (New.LocField (w.below F))ˣ).val) := rfl
    rw [hy_val, v_carayolLocFieldIncl_of_isSplit hsw, v_carayolLocCast]
    have hinv : ((Units.map (quatNrd : _ →*₀ _).toMonoidHom x)⁻¹ : (New.LocField (w.below F))ˣ).val =
        (quatNrd x.val)⁻¹ := by
      have hm := congrArg Units.val (inv_mul_cancel
        (Units.map (quatNrd : D.atFinPlace (w.below F) →*₀ New.LocField (w.below F)).toMonoidHom x))
      rw [Units.val_mul, Units.val_one] at hm
      exact eq_inv_of_mul_eq_one_left hm
    rw [hinv, map_inv₀, hv_det, WithZero.inv_exp, neg_neg]
  have hu : Valued.v (y * New.uniformizer (star w)).val = 1 := by
    rw [Units.val_mul, map_mul, hv_y, New.v_uniformizer, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  have h1 := hunr (y * New.uniformizer (star w)) hu
  rw [map_mul, map_mul] at h1
  exact eq_inv_of_mul_eq_one_left h1

/-- If `χ` is unramified at `star w`, the central factor of `carayolSimilS` evaluates under `χ`
to `((χ (New.locIdele (star w) (New.uniformizer (star w))))⁻¹) ^ 2`. -/
theorem carayolSplitCentralFactor_S_val {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    {χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ}
    (hunr : ∀ u : (New.LocField (star w))ˣ, Valued.v u.val = 1 → χ (New.locIdele (star w) u) = 1) :
    χ (carayolSplitCentralFactor w
        (Units.map φ_v.symm.toMonoidHom
          (TauCeti.diagGL ![New.uniformizer (w.below F), New.uniformizer (w.below F)]))) =
      ((χ (New.locIdele (star w) (New.uniformizer (star w))))⁻¹) ^ 2 := by
  let v := w.below F; let ϖ := New.uniformizer v
  let x := Units.map φ_v.symm.toMonoidHom (TauCeti.diagGL ![ϖ, ϖ])
  let y : (New.LocField (star w))ˣ :=
    Units.map ((carayolLocFieldIncl d (star w)).comp
      (carayolLocCast (star_place_below_eq w))).toMonoidHom
      (Units.map (quatNrd : D.atFinPlace v →*₀ New.LocField v).toMonoidHom x)⁻¹
  have hv_y : Valued.v y.val = WithZero.exp 2 := by
    have hsw : star (star w) ≠ star w := by rwa [star_star, ne_comm]
    have hy_val : y.val = carayolLocFieldIncl d (star w) (carayolLocCast (star_place_below_eq w)
        ((Units.map (quatNrd : D.atFinPlace v →*₀ New.LocField v).toMonoidHom x)⁻¹ :
          (New.LocField v)ˣ).val) := rfl
    rw [hy_val, v_carayolLocFieldIncl_of_isSplit hsw, v_carayolLocCast]
    have hinv : ((Units.map (quatNrd : _ →*₀ _).toMonoidHom x)⁻¹ : (New.LocField v)ˣ).val =
        (quatNrd x.val)⁻¹ := by
      have hm := congrArg Units.val (inv_mul_cancel
        (Units.map (quatNrd : D.atFinPlace v →*₀ New.LocField v).toMonoidHom x))
      rw [Units.val_mul, Units.val_one] at hm
      exact eq_inv_of_mul_eq_one_left hm
    have hdet : quatNrd x.val = ϖ.val * ϖ.val := by
      change quatNrd (φ_v.symm (TauCeti.diagGL ![ϖ, ϖ]).val) = _; rw [quatNrd_phi_symm_eq_det]; simp
    rw [hinv, hdet, map_inv₀, map_mul, New.v_uniformizer, ← WithZero.exp_add, WithZero.inv_exp]; rfl
  have hu : Valued.v (y * New.uniformizer (star w) ^ 2).val = 1 := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hv_y, New.v_uniformizer,
      ← WithZero.exp_nsmul, ← WithZero.exp_add]; simp
  have h1 := hunr (y * New.uniformizer (star w) ^ 2) hu
  rw [map_mul, map_pow, map_mul, map_pow] at h1
  rw [inv_pow]
  exact eq_inv_of_mul_eq_one_left h1

end Lib.HilbertGalois.Carayol
