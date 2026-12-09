module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeHeckeOp
import Lib.HilbertGalois.Carayol.CarayolGPrimeCompat

/-!
# Split-Place `T_v` Right-Balance on `carayolSimilProIwahoriAt`

Proves `isHeckeRightBalancedG'_splitT`: for any split place `w` with `w.below F ≠ w₁.below F`,
the `T_v` coset kernel `carayolSimilCosetElem w hstar φ_v` is right-balanced under
`carayolSimilProIwahoriAt w₁ φ₁ K₀`.
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Matrix Valued
open scoped MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section SplitTRightBalance

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma quat_conj_star_eq {R : Type*} [Field R] {a b : R} (q : (ℍ[R, a, 0, b])ˣ)
    (z : ℍ[R, a, 0, b]) :
    star (q⁻¹.val) * z * star q.val = q.val * z * q⁻¹.val := by
  have hmul_st (x : ℍ[R, a, 0, b]) : x * star x = ⟨quatNrd x, 0, 0, 0⟩ := by
    rcases x with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatNrd] <;> ring
  have hst_mul (x : ℍ[R, a, 0, b]) : star x * x = ⟨quatNrd x, 0, 0, 0⟩ := by
    rcases x with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatNrd] <;> ring
  have hnmul (x y : ℍ[R, a, 0, b]) : quatNrd (x * y) = quatNrd x * quatNrd y := by
    rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩; simp [quatNrd]; ring
  have hn_mul : quatNrd q.val * quatNrd q⁻¹.val = 1 := by
    rw [← hnmul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; simp [quatNrd]
  let c : Rˣ := ⟨quatNrd q.val, quatNrd q⁻¹.val, hn_mul, (mul_comm _ _).trans hn_mul⟩
  have hsc_l (r : R) (y : ℍ[R, a, 0, b]) : (⟨r, 0, 0, 0⟩ : ℍ[R, a, 0, b]) * y = r • y := by
    rcases y with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp
  have hsc_r (r : R) (y : ℍ[R, a, 0, b]) : y * (⟨r, 0, 0, 0⟩ : ℍ[R, a, 0, b]) = r • y := by
    rcases y with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [mul_comm]
  have hst_q : star q.val = c.val • q⁻¹.val := by
    have h := congrArg (q⁻¹.val * ·) (hmul_st q.val)
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, hsc_r] at h
    exact h
  have hst_qinv : star q⁻¹.val = c⁻¹.val • q.val := by
    have h := congrArg (· * q.val) (hst_mul q⁻¹.val)
    rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, hsc_l] at h
    change star q⁻¹.val = quatNrd q⁻¹.val • q.val
    exact h
  rw [hst_q, hst_qinv, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
    Units.inv_mul, one_smul]

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma transposeGL_mul' {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (g h : GL n R) : New.transposeGL (g * h) = New.transposeGL h * New.transposeGL g :=
  Units.ext (Matrix.transpose_mul g.val h.val)

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma transposeGL_mem_localIntGL' (v : New.FinPlace F) (g : GL (Fin 2) (New.LocField v)) :
    New.transposeGL g ∈ New.localIntGL (Fin 2) v ↔ g ∈ New.localIntGL (Fin 2) v := by
  simp only [New.localIntGL, New.mem_intGL, New.val_transposeGL, Matrix.transpose_apply,
    show (New.transposeGL g)⁻¹ = New.transposeGL g⁻¹ from Units.ext rfl]
  exact and_congr forall_comm forall_comm

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma basicCosetRep_mem_dim1' (v : New.FinPlace F) (L : CarayolDim1Subspace v) :
    New.basicCosetRep L.1 ∈ New.basicDoubleCoset (Fin 2) v 1 :=
  Eq.mp (congrArg (fun j ↦ New.basicCosetRep L.1 ∈ New.basicDoubleCoset (Fin 2) v j) L.2)
    (New.basicCosetRep_mem_basicDoubleCoset L.1)

omit [IsTotallyReal F] in
private lemma carayolAdelicAlg_ext' {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    {x y : carayolAdelicAlg D (cmCompositum F d)}
    (h : ∀ v : New.FinPlace (cmCompositum F d),
      carayolEvalAtE D (cmCompositum F d) v x = carayolEvalAtE D (cmCompositum F d) v y) : x = y := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> (ext1 v; first
    | exact congrArg QuaternionAlgebra.re (h v) | exact congrArg QuaternionAlgebra.imI (h v)
    | exact congrArg QuaternionAlgebra.imJ (h v) | exact congrArg QuaternionAlgebra.imK (h v))

private lemma evalAtE_singleAtE_self' {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    (w : New.FinPlace (cmCompositum F d)) (x : (carayolLocalAlg D (cmCompositum F d) w)ˣ) :
    carayolEvalAtE D (cmCompositum F d) w (carayolSingleAtE D d w x).val = x.val :=
  QuaternionAlgebra.ext (by change (1 + New.singleAdele w (x.1.re - 1)) w = x.1.re; simp)
    (by change (New.singleAdele w x.1.imI) w = x.1.imI; simp)
    (by change (New.singleAdele w x.1.imJ) w = x.1.imJ; simp)
    (by change (New.singleAdele w x.1.imK) w = x.1.imK; simp)

private lemma evalAtE_singleAtE_ne' {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    {v w : New.FinPlace (cmCompositum F d)} (h : v ≠ w)
    (x : (carayolLocalAlg D (cmCompositum F d) w)ˣ) :
    carayolEvalAtE D (cmCompositum F d) v (carayolSingleAtE D d w x).val = 1 :=
  QuaternionAlgebra.ext
    (by change (1 + New.singleAdele w (x.1.re - 1)) v = 1; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele w x.1.imI) v = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele w x.1.imJ) v = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele w x.1.imK) v = 0; simp [New.singleAdele_of_ne h])

omit [IsTotallyReal F] [Algebra F New.Ω] in
private def quatCast' {D : QuatAlg F} {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂) :
    D.atFinPlace u₂ →+* D.atFinPlace u₁ where
  toFun x := h ▸ x
  map_one' := by subst h; rfl
  map_mul' _ _ := by subst h; rfl
  map_zero' := by subst h; rfl
  map_add' _ _ := by subst h; rfl

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma val_cast_units' {D : QuatAlg F} {u₁ u₂ : New.FinPlace F} (h : u₁ = u₂)
    (y : (D.atFinPlace u₂)ˣ) :
    ((h ▸ y : (D.atFinPlace u₁)ˣ) : D.atFinPlace u₁) = quatCast' h y.val := by subst h; rfl

private lemma splitUnitRaw_conj_eq {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (q_u : D.QuatAdelic) (xL xL' y : (D.atFinPlace (w.below F))ˣ)
    (hy_fac : y = xL'⁻¹ * D.evalAt (w.below F) q_u * xL * (D.evalAt (w.below F) q_u)⁻¹) :
    (carayolSplitUnitRaw w xL')⁻¹ * (carayolQuatInclAdelic D (cmCompositum F d) q_u *
      carayolSplitUnitRaw w xL * (carayolQuatInclAdelic D (cmCompositum F d) q_u)⁻¹) =
      carayolSplitUnitRaw w y := by
  let v := w.below F
  apply Units.ext; apply carayolAdelicAlg_ext'; intro u'
  have hev_w (z : (D.atFinPlace v)ˣ) :
      carayolEvalAtE D (cmCompositum F d) w (carayolSplitUnitRaw w z).val =
        carayolLocalQuatIncl D d w z.val := by
    rw [carayolSplitUnitRaw, Units.val_mul, map_mul, evalAtE_singleAtE_self',
      evalAtE_singleAtE_ne' hstar.symm, mul_one]; rfl
  have hev_sw (z : (D.atFinPlace v)ˣ) :
      carayolEvalAtE D (cmCompositum F d) (star w) (carayolSplitUnitRaw w z).val =
        carayolLocalQuatIncl D d (star w) (quatCast' (star_place_below_eq w) (star z⁻¹.val)) := by
    rw [carayolSplitUnitRaw, Units.val_mul, map_mul, evalAtE_singleAtE_ne' hstar,
      evalAtE_singleAtE_self', one_mul]
    exact congrArg (carayolLocalQuatIncl D d (star w)) (val_cast_units' (star_place_below_eq w) _)
  have hev_ne {u₀ : New.FinPlace (cmCompositum F d)} (h1 : u₀ ≠ w) (h2 : u₀ ≠ star w)
      (z : (D.atFinPlace v)ˣ) :
      carayolEvalAtE D (cmCompositum F d) u₀ (carayolSplitUnitRaw w z).val = 1 := by
    rw [carayolSplitUnitRaw, Units.val_mul, map_mul, evalAtE_singleAtE_ne' h1,
      evalAtE_singleAtE_ne' h2, mul_one]
  have ev_inv {u₀ : New.FinPlace (cmCompositum F d)}
      {a : carayolAdelicUnits D (cmCompositum F d)}
      {b c : carayolLocalAlg D (cmCompositum F d) u₀}
      (ha : carayolEvalAtE D (cmCompositum F d) u₀ a.val = b) (hcb : c * b = 1) :
      carayolEvalAtE D (cmCompositum F d) u₀ a⁻¹.val = c := by
    calc carayolEvalAtE D (cmCompositum F d) u₀ a⁻¹.val
        = (c * b) * carayolEvalAtE D (cmCompositum F d) u₀ a⁻¹.val := by rw [hcb, one_mul]
      _ = c * (b * carayolEvalAtE D (cmCompositum F d) u₀ a⁻¹.val) := mul_assoc _ _ _
      _ = c := by rw [← ha, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, mul_one]
  rw [Units.val_mul, Units.val_mul, Units.val_mul, map_mul, map_mul, map_mul]
  by_cases hw : u' = w
  · rw [hw]
    have hxL'_inv := ev_inv (hev_w xL')
      (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
    have hqU_inv := ev_inv (carayolEvalAtE_quatInclAdelic D d w q_u)
      (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
    rw [hxL'_inv, hqU_inv, hev_w, hev_w, carayolEvalAtE_quatInclAdelic D d w q_u, hy_fac]
    simp only [Units.val_mul, map_mul, mul_assoc]
  · by_cases hsw : u' = star w
    · rw [hsw]
      have h_ev_cast (u₁ u₂ : New.FinPlace F) (h : u₁ = u₂) :
          quatCast' h (D.evalAt u₂ q_u).val = (D.evalAt u₁ q_u).val := by subst h; rfl
      have hqU_sw : carayolEvalAtE D (cmCompositum F d) (star w)
            (carayolQuatInclAdelic D (cmCompositum F d) q_u).val =
          carayolLocalQuatIncl D d (star w) (quatCast' (star_place_below_eq w) (D.evalAt v q_u).val) := by
        rw [carayolEvalAtE_quatInclAdelic, h_ev_cast ((star w).below F) v (star_place_below_eq w)]
      have hxL'_inv := ev_inv (hev_sw xL') (by
        rw [← map_mul, ← map_mul, ← star_mul, Units.mul_inv, star_one, map_one, map_one])
      have hqU_inv := ev_inv hqU_sw (by
        rw [← map_mul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, map_one])
      rw [hxL'_inv, hqU_sw, hev_sw, hqU_inv, hev_sw, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        ← map_mul, ← map_mul]
      congr 2
      rw [inv_inv, hy_fac, _root_.mul_inv_rev, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv,
        Units.val_mul, Units.val_mul, Units.val_mul, star_mul, star_mul, star_mul]
      simp only [mul_assoc]
      congr 1; rw [← mul_assoc (D.evalAt v q_u).val, ← mul_assoc (star (D.evalAt v q_u)⁻¹.val)]
      exact (quat_conj_star_eq (D.evalAt v q_u) (star xL⁻¹.val)).symm
    · have h1 := hev_ne hw hsw
      have hxL'_inv := ev_inv (h1 xL') (one_mul _)
      rw [hxL'_inv, h1 xL, h1 y, one_mul, mul_one, ← map_mul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, map_one]

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma mul_eq_of_conj_eq {G : Type*} [Group G] {u a b c : G}
    (h : b⁻¹ * (u * a * u⁻¹) = c) : u * a = b * (c * u) := by
  calc u * a = (u * a * u⁻¹) * u := (inv_mul_cancel_right (u * a) u).symm
    _ = (b * c) * u := by rw [← eq_mul_of_inv_mul_eq h]
    _ = b * (c * u) := mul_assoc _ _ _

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
private lemma group_conj_comm_left {G : Type*} [Group G] {u e q z : G}
    (hu : u = e * q) (hcomm : ∀ x : G, e * x = x * e) : u * z * u⁻¹ = q * z * q⁻¹ := by
  have hu_inv : u⁻¹ = q⁻¹ * e⁻¹ := by rw [hu, _root_.mul_inv_rev]
  rw [hu_inv, hu, mul_assoc e q z, mul_assoc e (q * z) (q⁻¹ * e⁻¹), ← mul_assoc (q * z) q⁻¹ e⁻¹,
    ← mul_assoc e (q * z * q⁻¹) e⁻¹, hcomm (q * z * q⁻¹), mul_assoc (q * z * q⁻¹) e e⁻¹,
    mul_inv_cancel, mul_one]

omit [IsTotallyReal F] in
private lemma sim_conj_cm_quat {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    {u : carayolAdelicUnits D (cmCompositum F d)}
    {e_u : (New.𝔸f (cmCompositum F d))ˣ} {q_u : D.QuatAdelic}
    (hu_eq : u = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
      carayolQuatInclAdelic D (cmCompositum F d) q_u)
    (z : carayolAdelicUnits D (cmCompositum F d)) :
    u * z * u⁻¹ = carayolQuatInclAdelic D (cmCompositum F d) q_u * z *
      (carayolQuatInclAdelic D (cmCompositum F d) q_u)⁻¹ :=
  group_conj_comm_left hu_eq fun x ↦ Units.ext <| by
    change (⟨e_u.val, 0, 0, 0⟩ : carayolAdelicAlg D (cmCompositum F d)) * x.val =
      x.val * ⟨e_u.val, 0, 0, 0⟩
    rcases x.val with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [mul_comm]

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma splitT_local_step {v : New.FinPlace F} (M_u : GL (Fin 2) (New.LocField v))
    (hM_u : M_u ∈ New.localIntGL (Fin 2) v) [Fintype (CarayolDim1Subspace v)] :
    ∃ σ : Equiv.Perm (CarayolDim1Subspace v), ∀ L : CarayolDim1Subspace v,
      (New.transposeGL (New.basicCosetRep (σ L).1))⁻¹ * M_u *
        New.transposeGL (New.basicCosetRep L.1) * M_u⁻¹ ∈ New.localIntGL (Fin 2) v := by
  classical
  let C (L : CarayolDim1Subspace v) := New.transposeGL (New.basicCosetRep L.1)
  have hM_ut : New.transposeGL M_u ∈ New.localIntGL (Fin 2) v := (transposeGL_mem_localIntGL' v M_u).mpr hM_u
  let X (L : CarayolDim1Subspace v) := New.basicCosetRep L.1 * New.transposeGL M_u
  have hX (L : CarayolDim1Subspace v) : X L ∈ New.basicDoubleCoset (Fin 2) v 1 := by
    simpa [X, mul_one] using New.mul_mul_mem_basicDoubleCoset (basicCosetRep_mem_dim1' v L)
      (New.localIntGL (Fin 2) v).one_mem hM_ut
  let σ₀ (L : CarayolDim1Subspace v) : CarayolDim1Subspace v :=
    ⟨New.residueKer (X L).val, New.finrank_residueKer (hX L)⟩
  have hA_int (L : CarayolDim1Subspace v) : (C (σ₀ L))⁻¹ * (M_u * C L) ∈ New.localIntGL (Fin 2) v := by
    have hmul := (New.mul_inv_mem_localIntGL_iff (hX L) (basicCosetRep_mem_dim1' v (σ₀ L))).mpr
      (New.residueKer_basicCosetRep (σ₀ L).1).symm
    have htr : New.transposeGL (X L * (New.basicCosetRep (σ₀ L).1)⁻¹) = (C (σ₀ L))⁻¹ * (M_u * C L) := by
      dsimp only [C, X]
      have h1 : New.transposeGL (New.basicCosetRep (σ₀ L).1)⁻¹ =
          (New.transposeGL (New.basicCosetRep (σ₀ L).1))⁻¹ := Units.ext rfl
      have h2 : New.transposeGL (New.transposeGL M_u) = M_u := Units.ext (Matrix.transpose_transpose _)
      rw [transposeGL_mul', h1, transposeGL_mul', h2]
    rw [← htr]; exact (transposeGL_mem_localIntGL' v _).mpr hmul
  have hσ_inj : Function.Injective σ₀ := fun L₁ L₂ h12 ↦ by
    have hmem12 : (C L₁)⁻¹ * C L₂ ∈ New.localIntGL (Fin 2) v := by
      have h1 : ((C (σ₀ L₁))⁻¹ * (M_u * C L₁))⁻¹ * ((C (σ₀ L₂))⁻¹ * (M_u * C L₂)) =
          (C L₁)⁻¹ * C L₂ := by rw [h12]; group
      rw [← h1]
      exact (New.localIntGL (Fin 2) v).mul_mem ((New.localIntGL (Fin 2) v).inv_mem (hA_int L₁)) (hA_int L₂)
    have htr : New.basicCosetRep L₂.1 * (New.basicCosetRep L₁.1)⁻¹ ∈ New.localIntGL (Fin 2) v := by
      have heq : New.transposeGL ((C L₁)⁻¹ * C L₂) = New.basicCosetRep L₂.1 * (New.basicCosetRep L₁.1)⁻¹ := by
        dsimp only [C]
        have h1 : New.transposeGL (New.transposeGL (New.basicCosetRep L₁.1))⁻¹ =
            (New.basicCosetRep L₁.1)⁻¹ := Units.ext (Matrix.transpose_transpose _)
        have h2 : New.transposeGL (New.transposeGL (New.basicCosetRep L₂.1)) =
            New.basicCosetRep L₂.1 := Units.ext (Matrix.transpose_transpose _)
        rw [transposeGL_mul', h1, h2]
      rw [← heq]; exact (transposeGL_mem_localIntGL' v _).mpr hmem12
    rw [New.mul_inv_mem_localIntGL_iff (basicCosetRep_mem_dim1' v L₂) (basicCosetRep_mem_dim1' v L₁),
      New.residueKer_basicCosetRep, New.residueKer_basicCosetRep] at htr
    exact Subtype.ext htr.symm
  refine ⟨Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hσ_inj), fun L ↦ ?_⟩
  change (C (σ₀ L))⁻¹ * M_u * C L * M_u⁻¹ ∈ New.localIntGL (Fin 2) v
  rw [mul_assoc (C (σ₀ L))⁻¹ M_u (C L)]
  exact (New.localIntGL (Fin 2) v).mul_mem (hA_int L) ((New.localIntGL (Fin 2) v).inv_mem hM_u)

private lemma splitUnit_conj_full {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (u : carayolSimilAdelic D d) (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic)
    (hu_eq : u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
      carayolQuatInclAdelic D (cmCompositum F d) q_u)
    (xL xL' y : (D.atFinPlace (w.below F))ˣ)
    (hy_fac : y = xL'⁻¹ * D.evalAt (w.below F) q_u * xL * (D.evalAt (w.below F) q_u)⁻¹) :
    u * carayolSplitUnitElem w hstar xL =
      carayolSplitUnitElem w hstar xL' * (carayolSplitUnitElem w hstar y * u) := by
  refine mul_eq_of_conj_eq (Subtype.ext ?_)
  have hrep1 : (carayolSplitUnitElem w hstar xL).1 = carayolSplitUnitRaw w xL := rfl
  have hrep2 : (carayolSplitUnitElem w hstar xL').1 = carayolSplitUnitRaw w xL' := rfl
  have hyel : (carayolSplitUnitElem w hstar y).1 = carayolSplitUnitRaw w y := rfl
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv,
    sim_conj_cm_quat hu_eq (carayolSplitUnitElem w hstar xL).1, hrep1, hrep2, hyel]
  exact splitUnitRaw_conj_eq w hstar q_u xL xL' y hy_fac

lemma isHeckeRightBalancedG'_splitT {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {K₀ : Subgroup (carayolSimilAdelic D d)}
    (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w) (hne : w.below F ≠ w₁.below F)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hK₀_v_int : ∀ u ∈ K₀, ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
      u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
        carayolQuatInclAdelic D (cmCompositum F d) q_u ∧
      Units.map φ_v.toMonoidHom (D.evalAt (w.below F) q_u) ∈ New.localIntGL (Fin 2) (w.below F))
    (hK₀_v_split : ∀ M ∈ New.localIntGL (Fin 2) (w.below F),
      carayolSplitUnitElem w hstar (Units.map φ_v.symm.toMonoidHom M) ∈ K₀)
    [Fintype (CarayolDim1Subspace (w.below F))] :
    IsHeckeRightBalancedG' (carayolSimilProIwahoriAt w₁ φ₁ K₀) Finset.univ (fun _ ↦ (1 : ℂ))
      (carayolSimilCosetElem w hstar φ_v) := by
  intro u hu
  obtain ⟨e_u, q_u, hu_eq, hM_u⟩ := hK₀_v_int u hu.1
  let M_u := Units.map φ_v.toMonoidHom (D.evalAt (w.below F) q_u)
  obtain ⟨σ, hσ⟩ := splitT_local_step M_u hM_u
  refine ⟨σ, fun L _ ↦ ⟨Finset.mem_univ _, rfl, ?_⟩⟩
  let C (L₀ : CarayolDim1Subspace (w.below F)) := New.transposeGL (New.basicCosetRep L₀.1)
  let M_y := (C (σ L))⁻¹ * M_u * C L * M_u⁻¹
  let y := Units.map φ_v.symm.toMonoidHom M_y
  have hy_mem : carayolSplitUnitElem w hstar y ∈ carayolSimilProIwahoriAt w₁ φ₁ K₀ :=
    ⟨hK₀_v_split M_y (hσ L), by
      change carayolSimilLocalMatrixAt w₁ φ₁ (carayolSplitUnitElem w hstar y) ∈ New.proIwahori
      rw [carayolSimilLocalMatrixAt_splitUnit_ne w₁ φ₁ hstar hne y]; exact New.proIwahori.one_mem⟩
  refine ⟨carayolSplitUnitElem w hstar y * u,
    (carayolSimilProIwahoriAt w₁ φ₁ K₀).mul_mem hy_mem hu, ?_⟩
  let xL := Units.map φ_v.symm.toMonoidHom (C L)
  let xL' := Units.map φ_v.symm.toMonoidHom (C (σ L))
  have hy_fac : y = xL'⁻¹ * D.evalAt (w.below F) q_u * xL * (D.evalAt (w.below F) q_u)⁻¹ := by
    have hsymm : Units.map φ_v.symm.toMonoidHom M_u = D.evalAt (w.below F) q_u :=
      Units.ext (φ_v.symm_apply_apply (D.evalAt (w.below F) q_u).val)
    dsimp only [y, M_y, xL, xL']
    simp only [map_mul, map_inv, hsymm]
  have hc1 : carayolSimilCosetElem w hstar φ_v L = carayolSplitUnitElem w hstar xL := rfl
  have hc2 : carayolSimilCosetElem w hstar φ_v (σ L) = carayolSplitUnitElem w hstar xL' := rfl
  rw [hc1, hc2]
  exact splitUnit_conj_full w hstar u e_u q_u hu_eq xL xL' y hy_fac

end SplitTRightBalance

end Lib.HilbertGalois.Carayol
