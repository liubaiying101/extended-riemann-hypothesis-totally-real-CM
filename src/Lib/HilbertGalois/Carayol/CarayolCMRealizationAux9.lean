module

public import Lib.ClassField.Local.ArtinMap
public import Lib.HilbertGalois.Carayol.CarayolSimilHeckeMatch
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux3
import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux8
import Lib.HilbertGalois.Carayol.CarayolLocalHeckeCosets
import Lib.HilbertGalois.Carayol.CarayolQuatFundSetAux
import Lib.HilbertGalois.Carayol.CarayolSimilOrderAux

/-!
# Carayol CM Realization Helpers (Part 9): Shifted Eigenform Data

Proves `exists_shifted_eigenform_data`: right-translates `f_D` to `f_D' z g := f_D z (g * q₀)`
with `f_D' z₀ 1 ≠ 0`, conjugate order `𝒪'`, open subgroup `K' ≤ D.adelicOrderUnits 𝒪'`, and
matching `IsMaximalCompactAt` + `(a_T, a_S)` eigenvalues outside `S' ⊇ S` disjoint from `T_approx`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Matrix
open scoped NumberField Quaternion Matrix

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section ShiftedData

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma evalAt_singleQuat_ne'' (D : QuatAlg F) {u v : New.FinPlace F} (h : u ≠ v)
    (x : (D.atFinPlace v)ˣ) : D.evalAt u (D.singleQuatUnit v x) = 1 := Units.ext <|
  QuaternionAlgebra.ext (by change (1 + New.singleAdele v (x.val.re - 1)) u = 1; simp [New.singleAdele_of_ne h])
    (by change New.singleAdele v x.val.imI u = 0; simp [New.singleAdele_of_ne h])
    (by change New.singleAdele v x.val.imJ u = 0; simp [New.singleAdele_of_ne h])
    (by change New.singleAdele v x.val.imK u = 0; simp [New.singleAdele_of_ne h])

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma evalAt_singleQuat_self'' (D : QuatAlg F) (v : New.FinPlace F)
    (x : (D.atFinPlace v)ˣ) : D.evalAt v (D.singleQuatUnit v x) = x := Units.ext <|
  QuaternionAlgebra.ext (by change (1 + New.singleAdele v (x.val.re - 1)) v = x.val.re; simp)
    (by change New.singleAdele v x.val.imI v = x.val.imI; simp)
    (by change New.singleAdele v x.val.imJ v = x.val.imJ; simp)
    (by change New.singleAdele v x.val.imK v = x.val.imK; simp)

omit [IsTotallyReal F] [Algebra F New.Ω] in
lemma singleQuatUnit_comm_of_evalAt_one (D : QuatAlg F) {v : New.FinPlace F}
    (x : (D.atFinPlace v)ˣ) {q : D.QuatAdelic} (hq : D.evalAt v q = 1) :
    D.singleQuatUnit v x * q = q * D.singleQuatUnit v x := by
  have hev_eq : ∀ u : New.FinPlace F, D.evalAt u (D.singleQuatUnit v x * q) =
      D.evalAt u (q * D.singleQuatUnit v x) := fun u ↦ by
    rw [map_mul, map_mul]
    by_cases huv : u = v
    · subst huv; rw [hq, mul_one, one_mul]
    · have h1 : D.evalAt u (D.singleQuatUnit v x) = 1 := Units.ext <| QuaternionAlgebra.ext
        (by change (1 + New.singleAdele v (x.val.re - 1)) u = 1; simp [New.singleAdele_of_ne huv])
        (by change New.singleAdele v x.val.imI u = 0; simp [New.singleAdele_of_ne huv])
        (by change New.singleAdele v x.val.imJ u = 0; simp [New.singleAdele_of_ne huv])
        (by change New.singleAdele v x.val.imK u = 0; simp [New.singleAdele_of_ne huv])
      rw [h1, one_mul, mul_one]
  refine Units.ext (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) <;>
    (ext1 u; have he := congrArg Units.val (hev_eq u)
     first | exact congrArg QuaternionAlgebra.re he | exact congrArg QuaternionAlgebra.imI he
           | exact congrArg QuaternionAlgebra.imJ he | exact congrArg QuaternionAlgebra.imK he)

omit [Algebra F New.Ω] in
theorem exists_shifted_eigenform_data {D : QuatAlg F} {𝒪 : D.QuatOrder} {τ₀ : InfinitePlace F}
    {hsplit : D.IsSplitAtInfPlace τ₀} (φ : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    {w : QuatWeight F} {K : Subgroup D.QuatAdelic}
    (hK_open : IsOpen (K : Set D.QuatAdelic)) (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    (S : Finset (New.FinPlace F))
    (hK_max : ∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S →
      IsMaximalCompactAt D K v (φ v hv))
    {f_D : IndefQuatFn D τ₀ w} (hf_D : f_D ∈ IndefQuatForms D τ₀ hsplit w K) (hf_ne : f_D ≠ 0)
    (a_T a_S : New.FinPlace F → ℂ)
    (ha_T : ∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S →
      indefQuatHeckeT D v (φ v hv) K f_D = a_T v • f_D)
    (ha_S : ∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S → ∀ z : UpperHalfPlane,
      quatRightTranslate (D.diagAtPlace v (φ v hv) (New.uniformizer v) (New.uniformizer v))
        (f_D z) = a_S v • f_D z)
    {ω_D : New.AlgHeckeChar F}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D.val.1 c : ℂ) • f_D z g)
    (T_approx : Finset (New.FinPlace F)) (hT_S : ∀ v ∈ T_approx, v ∉ S)
    (hT_split : ∀ v ∈ T_approx, D.IsSplitAtFinPlace v) :
    ∃ (z₀ : UpperHalfPlane) (𝒪' : D.QuatOrder) (K' : Subgroup D.QuatAdelic)
      (φ' : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
        D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
      (f_D' : IndefQuatFn D τ₀ w) (S' : Finset (New.FinPlace F)),
      IsOpen (K' : Set D.QuatAdelic) ∧
      K' ≤ D.adelicOrderUnits 𝒪' ∧
      (∀ v ∈ T_approx, v ∉ S') ∧
      S ⊆ S' ∧
      (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S' →
        IsMaximalCompactAt D K' v (φ' v hv)) ∧
      f_D' ∈ IndefQuatForms D τ₀ hsplit w K' ∧
      f_D' z₀ 1 ≠ 0 ∧
      (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S' →
        indefQuatHeckeT D v (φ' v hv) K' f_D' = a_T v • f_D') ∧
      (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S' → ∀ z g,
        f_D' z (g * D.diagAtPlace v (φ' v hv) (New.uniformizer v) (New.uniformizer v)) =
          a_S v • f_D' z g) ∧
      (∀ (c : (New.𝔸f F)ˣ) z g,
        f_D' z (g * carayolQuatScalarUnit D c) = (ω_D.val.1 c : ℂ) • f_D' z g) := by
  classical
  obtain ⟨z₀, q₀, hfq₀⟩ : ∃ z₀ q₀, f_D z₀ q₀ ≠ 0 := by
    by_contra h; push Not at h; exact hf_ne (funext fun z ↦ funext fun g ↦ h z g)
  obtain ⟨γ_t, hγ_approx⟩ := exists_approx_unit_of_finset D φ q₀ T_approx hT_split
  let 𝒪' := conjQuatOrder D 𝒪 γ_t
  let K₁ : Subgroup D.QuatAdelic := Subgroup.map (MulAut.conj q₀).toMonoidHom K
  have hK₁_open : IsOpen (K₁ : Set D.QuatAdelic) := by
    have heq : (K₁ : Set D.QuatAdelic) = (fun x : D.QuatAdelic ↦ q₀⁻¹ * x * q₀) ⁻¹' K := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy
      · intro hx; exact ⟨q₀⁻¹ * x * q₀, hx, by simp [mul_assoc]⟩
    rw [heq]; exact hK_open.preimage (continuous_mul_const_quatAdelic D q₀)
  let K' : Subgroup D.QuatAdelic := K₁ ⊓ D.adelicOrderUnits 𝒪'
  have hO'_open : IsOpen (D.adelicOrderUnits 𝒪' : Set D.QuatAdelic) := by
    let U := quatAdelicCongr D 𝒪' 1
    have hU_open : IsOpen (U : Set D.QuatAdelic) := isOpen_quatAdelicCongr D 𝒪' one_ne_zero
    have hU_le : U ≤ D.adelicOrderUnits 𝒪' := fun q ⟨⟨y, hy, hy_eq⟩, ⟨y', hy', hy'_eq⟩⟩ u ↦
      ⟨by change quatMap (New.evalAt u) q.val ∈ _; rw [hy_eq, map_add, map_one, map_zsmul]
          exact (D.localOrder 𝒪' u).add_mem (D.localOrder 𝒪' u).one_mem
            ((D.localOrder 𝒪' u).toAddSubgroup.zsmul_mem (hy u) _),
       by change quatMap (New.evalAt u) q⁻¹.val ∈ _; rw [hy'_eq, map_add, map_one, map_zsmul]
          exact (D.localOrder 𝒪' u).add_mem (D.localOrder 𝒪' u).one_mem
            ((D.localOrder 𝒪' u).toAddSubgroup.zsmul_mem (hy' u) _)⟩
    let _ : ContinuousMul D.AdelicRing := ⟨continuous_quat_mul⟩
    have h_eq : (D.adelicOrderUnits 𝒪' : Set D.QuatAdelic) =
        ⋃ u ∈ (D.adelicOrderUnits 𝒪' : Set D.QuatAdelic),
          (fun x : D.QuatAdelic ↦ x * u⁻¹) ⁻¹' (U : Set D.QuatAdelic) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe]
      exact ⟨fun hx ↦ ⟨x, hx, by simp [U.one_mem]⟩,
        fun ⟨u, hu, hxu⟩ ↦ by simpa using (D.adelicOrderUnits 𝒪').mul_mem (hU_le hxu) hu⟩
    rw [h_eq]; exact isOpen_iUnion fun u ↦ isOpen_iUnion fun _ ↦ hU_open.preimage (continuous_id.mul continuous_const)
  have hK'_open : IsOpen (K' : Set D.QuatAdelic) := hK₁_open.inter hO'_open
  let conjAlg (v : New.FinPlace F) (q : (D.atFinPlace v)ˣ) :
      D.atFinPlace v ≃ₐ[New.LocField v] D.atFinPlace v :=
    { toFun x := q.val * x * q⁻¹.val
      invFun x := q⁻¹.val * x * q.val
      left_inv x := by simp [mul_assoc]
      right_inv x := by simp [mul_assoc]
      map_mul' x y := by simp [mul_assoc]
      map_add' x y := by rw [mul_add, add_mul]
      commutes' c := by
        change q.val * algebraMap (New.LocField v) (D.atFinPlace v) c * q⁻¹.val = _
        rw [← Algebra.commutes, mul_assoc (algebraMap (New.LocField v) (D.atFinPlace v) c),
          ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] }
  let φ' (v : New.FinPlace F) (hv : D.IsSplitAtFinPlace v) :
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v) :=
    (conjAlg v (D.evalAt v q₀)⁻¹).trans (φ v hv)
  let f_D' : IndefQuatFn D τ₀ w := fun z g ↦ f_D z (g * q₀)
  have hf'_one : f_D' z₀ 1 ≠ 0 := by simpa [f_D'] using hfq₀
  let S_bad : Finset (New.FinPlace F) :=
    (cofinite_mem_localOrder D 𝒪 q₀).toFinset ∪
      (cofinite_mem_localOrder D 𝒪 (D.diagEmb γ_t)).toFinset
  let S' : Finset (New.FinPlace F) := S ∪ (S_bad \ T_approx)
  have hconj_shift (v : New.FinPlace F) (y_v : (D.atFinPlace v)ˣ) (g : D.QuatAdelic) :
      g * D.singleQuatUnit v ((D.evalAt v q₀) * y_v * (D.evalAt v q₀)⁻¹) * q₀ =
        (g * q₀) * D.singleQuatUnit v y_v := by
    let s_v := D.singleQuatUnit v (D.evalAt v q₀)
    have hq_eq : q₀ = s_v * (s_v⁻¹ * q₀) := by group
    have h_away : D.evalAt v (s_v⁻¹ * q₀) = 1 := by
      rw [map_mul, map_inv, evalAt_singleQuat_self'', inv_mul_cancel]
    have hs_eq : D.singleQuatUnit v ((D.evalAt v q₀) * y_v * (D.evalAt v q₀)⁻¹) =
        s_v * D.singleQuatUnit v y_v * s_v⁻¹ := by simp [s_v]
    rw [hs_eq]
    calc g * (s_v * D.singleQuatUnit v y_v * s_v⁻¹) * q₀
        = g * (s_v * D.singleQuatUnit v y_v * s_v⁻¹) * (s_v * (s_v⁻¹ * q₀)) := by rw [← hq_eq]
      _ = g * s_v * (D.singleQuatUnit v y_v * (s_v⁻¹ * q₀)) := by group
      _ = g * s_v * ((s_v⁻¹ * q₀) * D.singleQuatUnit v y_v) := by
          rw [singleQuatUnit_comm_of_evalAt_one D _ h_away]
      _ = (g * q₀) * D.singleQuatUnit v y_v := by
          calc g * s_v * ((s_v⁻¹ * q₀) * D.singleQuatUnit v y_v)
              = (g * (s_v * (s_v⁻¹ * q₀))) * D.singleQuatUnit v y_v := by group
            _ = (g * q₀) * D.singleQuatUnit v y_v := by rw [← hq_eq]
  have hmax' (v : New.FinPlace F) (hv : D.IsSplitAtFinPlace v) (hvS' : v ∉ S') :
      IsMaximalCompactAt D K' v (φ' v hv) := by
    have hvS : v ∉ S := fun h ↦ hvS' (Finset.mem_union_left _ h)
    have hmax_v := hK_max v hv hvS
    refine ⟨fun g₀ ↦ ?_, fun k hk ↦ ?_⟩
    · let g_loc : GL (Fin 2) (New.LocField v) :=
        Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) g₀
      let x : D.QuatAdelic := D.singleQuatUnit v (Units.map (φ v hv).symm.toMonoidHom g_loc)
      let x' : D.QuatAdelic := D.singleQuatUnit v (Units.map (φ' v hv).symm.toMonoidHom g_loc)
      have hx_K : x ∈ K := hmax_v.1 g₀
      have hx'_conj : x' = q₀ * x * q₀⁻¹ := by
        have hsym : D.singleQuatUnit v (Units.map (φ' v hv).symm.toMonoidHom g_loc) =
            D.singleQuatUnit v ((D.evalAt v q₀) * Units.map (φ v hv).symm.toMonoidHom g_loc *
              (D.evalAt v q₀)⁻¹) := by
          congr 1; apply Units.ext; change (φ' v hv).symm g_loc.val = _; simp [φ', conjAlg]
        change x' = _ at hsym
        have heq : x' * q₀ = q₀ * x := by
          rw [hsym]
          calc D.singleQuatUnit v ((D.evalAt v q₀) * Units.map (φ v hv).symm.toMonoidHom g_loc *
                (D.evalAt v q₀)⁻¹) * q₀
              = 1 * D.singleQuatUnit v ((D.evalAt v q₀) * Units.map (φ v hv).symm.toMonoidHom g_loc *
                (D.evalAt v q₀)⁻¹) * q₀ := by rw [one_mul]
            _ = (1 * q₀) * D.singleQuatUnit v (Units.map (φ v hv).symm.toMonoidHom g_loc) :=
                hconj_shift v (Units.map (φ v hv).symm.toMonoidHom g_loc) 1
            _ = q₀ * x := by rw [one_mul]
        exact eq_mul_inv_iff_mul_eq.mpr heq
      have hx'_K1 : x' ∈ K₁ := ⟨x, hx_K, hx'_conj.symm⟩
      have hx'_ord : x' ∈ D.adelicOrderUnits 𝒪' := fun u ↦ by
        rw [localOrder_conjQuatOrder, localOrder_conjQuatOrder]
        by_cases huv : u = v
        · subst huv
          have hc1 : ∀ z : D.QuatAdelic,
              (D.evalAt u (D.diagEmb γ_t)⁻¹).val * (D.evalAt u z).val *
                (D.evalAt u (D.diagEmb γ_t)).val =
              (D.evalAt u ((D.diagEmb γ_t)⁻¹ * z * D.diagEmb γ_t)).val := fun z ↦ by
            simp [mul_assoc]
          rw [hc1 x', hc1 x'⁻¹]
          have hconj_g (z : D.QuatAdelic) :
              (D.diagEmb γ_t)⁻¹ * (q₀ * z * q₀⁻¹) * D.diagEmb γ_t =
                (q₀⁻¹ * D.diagEmb γ_t)⁻¹ * z * (q₀⁻¹ * D.diagEmb γ_t) := by group
          rw [hx'_conj, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc q₀,
            hconj_g x, hconj_g x⁻¹]
          by_cases huT : u ∈ T_approx
          · have happrox := hγ_approx u huT hv
            let u_mat : GL (Fin 2) (New.LocField u) :=
              Units.map (φ u hv).toMonoidHom (D.evalAt u (q₀⁻¹ * D.diagEmb γ_t))
            have hu_eq (i j : Fin 2) : (u_mat.val - 1) i j =
                ((φ u hv) (quatMap (New.evalAt u) (q₀⁻¹.val * (D.diagEmb γ_t).val)) - 1) i j := by
              change ((φ u hv) (quatMap (New.evalAt u) (q₀⁻¹ * D.diagEmb γ_t).val) - 1) i j = _
              rw [Units.val_mul]
            have hu_int : u_mat ∈ New.localIntGL (Fin 2) u := by
              have hm_le (i j) : Valued.v (u_mat.val i j) ≤ 1 := by
                have hadd : u_mat.val i j = (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) i j +
                    (u_mat.val - 1) i j := by simp
                rw [hadd, hu_eq i j]
                refine Valued.v.map_add_le ?_ (happrox i j).le
                by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
              have hdet_sub : Valued.v (u_mat.val.det - 1) < 1 := by
                have hd : u_mat.val.det - 1 = (u_mat.val - 1) 0 0 * u_mat.val 1 1 +
                    (u_mat.val - 1) 1 1 - (u_mat.val - 1) 0 1 * (u_mat.val - 1) 1 0 := by
                  rw [Matrix.det_fin_two]; simp; ring
                rw [hd]
                refine Valued.v.map_sub_lt (Valued.v.map_add_lt ?_ (hu_eq 1 1 ▸ happrox 1 1)) ?_
                · rw [map_mul]; exact mul_lt_one_of_lt_of_le (hu_eq 0 0 ▸ happrox 0 0) (hm_le 1 1)
                · rw [map_mul]
                  exact mul_lt_one_of_lt_of_le (hu_eq 0 1 ▸ happrox 0 1) (hu_eq 1 0 ▸ happrox 1 0).le
              have hdet_v1 : Valued.v u_mat.val.det = 1 := by
                have hle : Valued.v u_mat.val.det ≤ 1 := by
                  rw [show u_mat.val.det = 1 + (u_mat.val.det - 1) by ring]
                  exact Valued.v.map_add_le (by rw [map_one]) hdet_sub.le
                refine le_antisymm hle (not_lt.mp fun hlt ↦ ?_)
                have h1 : Valued.v (1 : New.LocField u) < 1 := by
                  rw [show (1 : New.LocField u) = u_mat.val.det - (u_mat.val.det - 1) by ring]
                  exact Valued.v.map_sub_lt hlt hdet_sub
                rw [map_one] at h1; exact lt_irrefl _ h1
              have hdet_ne : u_mat.val.det ≠ 0 := fun h0 ↦ by
                rw [h0, map_zero] at hdet_v1; exact zero_ne_one hdet_v1
              have hinv_eq : u_mat⁻¹.val = u_mat.val.det⁻¹ • u_mat.val.adjugate := by
                have h1 : (u_mat.val.det⁻¹ • u_mat.val.adjugate) * u_mat.val = 1 := by
                  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
                    inv_mul_cancel₀ hdet_ne, one_smul]
                rw [← one_mul u_mat⁻¹.val, ← h1, Matrix.mul_assoc, ← Units.val_mul,
                  mul_inv_cancel, Units.val_one, Matrix.mul_one]
              refine New.mem_intGL.mpr ⟨fun i j ↦ New.mem_LocInt.mpr (hm_le i j), fun i j ↦ ?_⟩
              rw [hinv_eq, Matrix.smul_apply, smul_eq_mul]
              refine (New.LocInt u).toSubring.mul_mem
                (New.mem_LocInt.mpr (by rw [map_inv₀, hdet_v1, inv_one])) ?_
              fin_cases i <;> fin_cases j <;>
                simp [Matrix.adjugate_fin_two, New.mem_LocInt.mpr (hm_le _ _),
                  (New.LocInt u).toSubring.neg_mem]
            have hloc_iff := localOrder_eq_mat_of_isMaximalCompactAt hK_le hmax_v
            have hinv_int : u_mat⁻¹ ∈ New.localIntGL (Fin 2) u := (New.localIntGL (Fin 2) u).inv_mem hu_int
            have hx_mat : Units.map (φ u hv).toMonoidHom (D.evalAt u x) = g_loc := Units.ext <| by
              change (φ u hv) (D.evalAt u x).val = _; rw [evalAt_singleQuat_self'']
              exact (φ u hv).apply_symm_apply _
            have hxm : Units.map (φ u hv).toMonoidHom
                (D.evalAt u ((q₀⁻¹ * D.diagEmb γ_t)⁻¹ * x * (q₀⁻¹ * D.diagEmb γ_t))) ∈ New.localIntGL (Fin 2) u := by
              rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, hx_mat]
              exact (New.localIntGL (Fin 2) u).mul_mem ((New.localIntGL (Fin 2) u).mul_mem hinv_int
                ⟨g₀, rfl⟩) hu_int
            have hxim : Units.map (φ u hv).toMonoidHom
                (D.evalAt u ((q₀⁻¹ * D.diagEmb γ_t)⁻¹ * x⁻¹ * (q₀⁻¹ * D.diagEmb γ_t))) ∈ New.localIntGL (Fin 2) u := by
              rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv, map_inv, hx_mat]
              exact (New.localIntGL (Fin 2) u).mul_mem ((New.localIntGL (Fin 2) u).mul_mem hinv_int
                ((New.localIntGL (Fin 2) u).inv_mem ⟨g₀, rfl⟩)) hu_int
            refine ⟨(hloc_iff _).mpr ⟨Matrix.of fun i j ↦ ⟨_, (New.mem_intGL.mp hxm).1 i j⟩, by ext; rfl⟩,
              (hloc_iff _).mpr ⟨Matrix.of fun i j ↦ ⟨_, (New.mem_intGL.mp hxim).1 i j⟩, by ext; rfl⟩⟩
          · have hu_not_bad : u ∉ S_bad := fun h ↦ hvS' (Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨h, huT⟩))
            have hq₀_ord : (D.evalAt u q₀).val ∈ D.localOrder 𝒪 u ∧
                ((D.evalAt u q₀)⁻¹).val ∈ D.localOrder 𝒪 u := by
              by_contra hn; exact hu_not_bad (Finset.mem_union_left _
                ((Set.Finite.mem_toFinset _).mpr (by simpa [map_inv] using hn)))
            have hγ_ord : (D.evalAt u (D.diagEmb γ_t)).val ∈ D.localOrder 𝒪 u ∧
                ((D.evalAt u (D.diagEmb γ_t))⁻¹).val ∈ D.localOrder 𝒪 u := by
              by_contra hn; exact hu_not_bad (Finset.mem_union_right _
                ((Set.Finite.mem_toFinset _).mpr (by simpa [map_inv] using hn)))
            have hx_ord : (D.evalAt u x).val ∈ D.localOrder 𝒪 u ∧
                ((D.evalAt u x)⁻¹).val ∈ D.localOrder 𝒪 u := by
              simpa [map_inv] using hK_le hx_K u
            have ha_ord : ((D.evalAt u (q₀⁻¹ * D.diagEmb γ_t))⁻¹).val ∈ D.localOrder 𝒪 u := by
              rw [map_mul, map_inv, _root_.mul_inv_rev, inv_inv, Units.val_mul]
              exact (D.localOrder 𝒪 u).mul_mem hγ_ord.2 hq₀_ord.1
            have hb_ord : (D.evalAt u (q₀⁻¹ * D.diagEmb γ_t)).val ∈ D.localOrder 𝒪 u := by
              rw [map_mul, map_inv, Units.val_mul]
              exact (D.localOrder 𝒪 u).mul_mem hq₀_ord.2 hγ_ord.1
            refine ⟨?_, ?_⟩
            · rw [map_mul, map_mul, Units.val_mul, Units.val_mul]
              exact (D.localOrder 𝒪 u).mul_mem ((D.localOrder 𝒪 u).mul_mem ha_ord hx_ord.1) hb_ord
            · rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]
              exact (D.localOrder 𝒪 u).mul_mem ((D.localOrder 𝒪 u).mul_mem ha_ord hx_ord.2) hb_ord
        · have hx'_ne : D.evalAt u x' = 1 := evalAt_singleQuat_ne'' D huv _
          have hx'i_ne : D.evalAt u x'⁻¹ = 1 := by rw [map_inv, hx'_ne, inv_one]
          rw [hx'_ne, hx'i_ne]
          simp [mul_one, (D.localOrder 𝒪 u).one_mem]
      exact ⟨hx'_K1, hx'_ord⟩
    · obtain ⟨g₀, hg₀⟩ := hmax_v.2 (q₀⁻¹ * k * q₀) (by
        obtain ⟨y, hy, hy_eq⟩ := hk.1
        simpa [← hy_eq, mul_assoc] using hy)
      refine ⟨g₀, ?_⟩
      apply Units.ext; change _ = (φ' v hv) (D.evalAt v k).val
      have h1 := congrArg Units.val hg₀
      change (Matrix.GeneralLinearGroup.map _ g₀).val =
        (φ v hv) ((D.evalAt v q₀)⁻¹.val * (D.evalAt v k).val * (D.evalAt v q₀).val) at h1
      simpa [φ', conjAlg] using h1
  have hf'_mem : f_D' ∈ IndefQuatForms D τ₀ hsplit w K' := by
    refine ⟨fun γ hγ g z ↦ ?_, fun u hu z g ↦ ?_, fun g idx ↦ hf_D.2.2 (g * q₀) idx⟩
    · convert hf_D.1 γ hγ (g * q₀) z using 2
      funext u; simp [f_D', mul_assoc]
    obtain ⟨y, hy, hy_eq⟩ := hu.1
    change f_D z (g * u * q₀) = f_D z (g * q₀)
    have heq : g * u * q₀ = (g * q₀) * y := by
      simp [← hy_eq, mul_assoc]
    rw [heq]; exact hf_D.2.1 y hy z (g * q₀)
  refine ⟨z₀, 𝒪', K', φ', f_D', S', hK'_open, inf_le_right,
    fun v hv ↦ by simp [S', hT_S v hv, hv], Finset.subset_union_left, hmax',
    hf'_mem, hf'_one, fun v hv hvS' ↦ ?_, fun v hv hvS' z g ↦ ?_, fun c z g ↦ ?_⟩
  · have hvS : v ∉ S := fun h ↦ hvS' (Finset.mem_union_left _ h)
    ext z g i
    rw [indefQuatHeckeT_eq_sum_carayolDim1Subspace D v (φ' v hv) (hmax' v hv hvS') f_D' hf'_mem.2.1]
    have hT := congrFun (congrFun (ha_T v hv hvS) z) (g * q₀)
    rw [indefQuatHeckeT_eq_sum_carayolDim1Subspace D v (φ v hv) (hK_max v hv hvS) f_D hf_D.2.1] at hT
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hT ⊢
    have hTi := congrFun hT i
    rw [Finset.sum_apply] at hTi
    change _ = (a_T v • f_D z (g * q₀)) i
    rw [← hTi]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    have hcos := hconj_shift v (Units.map (φ v hv).symm.toMonoidHom (New.transposeGL (New.basicCosetRep L.1))) g
    have hL1 : L.1 ≠ ⊥ := by intro h; have := L.2; rw [h, finrank_bot] at this; omega
    have hL2 : L.1 ≠ ⊤ := by
      intro h; have := L.2; rw [h, finrank_top, Module.finrank_fin_fun] at this; omega
    have hcos_eq : carayolCosetElem D v (φ' v hv) L.1 =
        D.singleQuatUnit v ((D.evalAt v q₀) *
          Units.map (φ v hv).symm.toMonoidHom (New.transposeGL (New.basicCosetRep L.1)) *
          (D.evalAt v q₀)⁻¹) := by
      simp only [carayolCosetElem, hL1, ↓reduceIte, hL2]
      refine congrArg (D.singleQuatUnit v) (Units.ext ?_)
      change (φ' v hv).symm _ = _; simp [φ', conjAlg, inv_inv]
    change f_D z (g * carayolCosetElem D v (φ' v hv) L.1 * q₀) i =
      f_D z (g * q₀ * carayolCosetElem D v (φ v hv) L.1) i
    rw [hcos_eq, show carayolCosetElem D v (φ v hv) L.1 =
        D.singleQuatUnit v (Units.map (φ v hv).symm.toMonoidHom
          (New.transposeGL (New.basicCosetRep L.1))) by simp [carayolCosetElem, hL1, hL2], hcos]
  · have hvS : v ∉ S := fun h ↦ hvS' (Finset.mem_union_left _ h)
    have hS := congrFun (ha_S v hv hvS z) (g * q₀)
    have hdiag := hconj_shift v (Units.map (φ v hv).symm.toMonoidHom
      (TauCeti.diagGL ![New.uniformizer v, New.uniformizer v])) g
    change f_D z (g * D.diagAtPlace v (φ' v hv) (New.uniformizer v) (New.uniformizer v) * q₀) =
      a_S v • f_D z (g * q₀)
    have hdiag_eq : D.diagAtPlace v (φ' v hv) (New.uniformizer v) (New.uniformizer v) =
        D.singleQuatUnit v ((D.evalAt v q₀) *
          Units.map (φ v hv).symm.toMonoidHom (TauCeti.diagGL ![New.uniformizer v, New.uniformizer v]) *
          (D.evalAt v q₀)⁻¹) := by
      refine congrArg (D.singleQuatUnit v) (Units.ext ?_)
      change (φ' v hv).symm _ = _
      simp [φ', conjAlg, inv_inv]
    rw [hdiag_eq, hdiag]; exact hS
  · change f_D z (g * carayolQuatScalarUnit D c * q₀) = (ω_D.val.1 c : ℂ) • f_D z (g * q₀)
    have hcomm : carayolQuatScalarUnit D c * q₀ = q₀ * carayolQuatScalarUnit D c :=
      Units.ext (by rcases q₀ with ⟨⟨_, _, _, _⟩, _⟩; ext <;> simp [carayolQuatScalarUnit] <;> ring)
    rw [mul_assoc, hcomm, ← mul_assoc]
    exact hω c z (g * q₀)

end ShiftedData

end Lib.HilbertGalois.Carayol
